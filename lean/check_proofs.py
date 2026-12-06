"""Export the public roots, or replay an existing export, using independent Nanoda."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def catalog(path, roots):
    names = {0:""}
    found = set()
    axioms = set()
    with path.open(encoding="utf-8") as source:
        for line in source:
            entry = json.loads(line)
            if "in" in entry:
                part = entry.get("str") or entry["num"]
                prefix = names[part["pre"]]
                suffix = str(part.get("str",part.get("num")))
                names[entry["in"]] = prefix+"."+suffix if prefix else suffix
            for key in ("thm","theorem","axiom"):
                if key in entry:
                    name = names[entry[key]["name"]]
                    if name in roots:
                        found.add(name)
                    if key == "axiom":
                        axioms.add(name)
    if roots != found:
        raise ValueError(f"Missing exported theorem roots: {sorted(roots-found)}")
    return sorted(axioms)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build-dir", type=Path,default=Path(__file__).resolve().parent)
    p.add_argument("--audit-file", default="AxiomAudit.lean")
    p.add_argument("--module", default="VolumePaper")
    p.add_argument("--direct", action="store_true", help="Use an explicitly prepared LEAN_PATH instead of Lake")
    source = p.add_mutually_exclusive_group(required=True)
    source.add_argument("--exporter", type=Path)
    source.add_argument("--existing-export", type=Path, help="gzip-compressed NDJSON")
    p.add_argument("--checker", required=True, help="Nanoda executable path")
    p.add_argument("--checker-threads",type=int,default=2,
                   help="Degree of parallelism for the independent kernel.")
    p.add_argument("--wsl-distro", help="Optional WSL distribution hosting the checker")
    p.add_argument("--output",type=Path,required=True)
    a=p.parse_args()
    if a.checker_threads<1:
        p.error("--checker-threads must be positive")
    out=a.output.resolve()
    out.mkdir(exist_ok=True,parents=True)
    build=a.build_dir.resolve()
    roots=re.findall(r"^#print axioms (\S+)$",(build/"VolumePaper"/a.audit_file).read_text(),re.M)
    if not roots or len(set(roots))!=len(roots):
        raise ValueError("Missing or duplicate audit roots")
    raw=Path(tempfile.mkdtemp(prefix="volume-paper-export-"))/"proofs.ndjson"
    if a.exporter:
        with raw.open("wb") as dest, (out/"export.log").open("wb") as log:
            cmd = [] if a.direct else ["lake", "env"]
            subprocess.run(cmd+[str(a.exporter.resolve()),a.module,"--",*roots],
                           cwd=build,stdout=dest,stderr=log,check=True)
    else:
        with gzip.open(a.existing_export,"rb") as src, raw.open("wb") as dest:
            shutil.copyfileobj(src,dest)
    axioms=catalog(raw,set(roots))
    allowed={"propext","Classical.choice","Quot.sound"}
    if set(axioms)!=allowed:
        raise ValueError(f"Export axiom declaration mismatch: {axioms}")
    prefix=["wsl","-d",a.wsl_distro,"--exec"] if a.wsl_distro else []
    def native(path):
        if prefix:
            return subprocess.check_output(prefix+["wslpath","-u",path.as_posix()],text=True).strip()
        return str(path)
    config=dict(export_file_path=native(raw),num_threads=a.checker_threads,stack_size_bytes=67108864,
                permitted_axioms=sorted(allowed),unpermitted_axiom_hard_error=True,
                nat_extension=True,string_extension=True,print_success_message=True,
                pp_to_stdout=True,print_axioms=True,pp_declars=roots)
    cfg=out/"nanoda-config.json"
    cfg.write_text(json.dumps(config,indent=2)+"\n",encoding="utf-8")
    start=time.monotonic()
    with (out/"nanoda.log").open("wb") as log:
        proc=subprocess.run(prefix+[a.checker,native(cfg)],stdout=log,stderr=subprocess.STDOUT)
    elapsed=time.monotonic()-start
    result=(out/"nanoda.log").read_text(encoding="utf-8")
    count=re.search(r"Checked (\d+) declarations with no errors",result)
    if proc.returncode or not count:
        raise RuntimeError(f"Checker failed with exit {proc.returncode}; see nanoda.log")
    archive=out/"proofs.ndjson.gz"
    if a.exporter:
        with raw.open("rb") as src, archive.open("wb") as dest:
            with gzip.GzipFile(filename="",mode="wb",fileobj=dest,compresslevel=6,mtime=0) as packed:
                shutil.copyfileobj(src,packed)
    else:
        archive=a.existing_export
    receipt=dict(status="PASS",checker="Nanoda",exit_code=proc.returncode,
                 roots=roots,roots_found=len(roots),checked_declarations=int(count[1]),
                 export_bytes=raw.stat().st_size,export_sha256=digest(raw),gzip_sha256=digest(archive),
                 axioms=axioms,elapsed_checker_seconds=elapsed,checker_threads=a.checker_threads,
                 nat_extension=True,string_extension=True)
    (out/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
    print(f"{len(roots)} roots; {count[1]} declarations; independent checker PASS")


if __name__=="__main__":
    main()
