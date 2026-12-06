import VolumePaper.PairEndFiniteWaterfilledMoments
import VolumePaper.PairEndFiniteFlatOrder
import VolumePaper.PairEndDirectMean
import VolumePaper.PairEndDirectPointLayout

namespace VolumePaper.PairEnd
open Finset VolumePaper.Diffuse VolumePaper.Model
noncomputable section

theorem exact_pair_dpp_mass {n : ℕ} (v : Fin n→ℝ) (vp : ∀i,0<v i)
    (i j : Fin n) (ne : i≠j) (mass : ∑k∈(univ.erase i).erase j,v k=1) :
    let s := (univ.erase i).erase j
    let a := v i
    let b := v j
    let u := espOn v s 2
    let t := espOn v s 3
    (y v 2/3)*(a*b+a+b+u) = a*b+(a+b)*u+t := by
  let r := univ.erase i
  let s := r.erase j
  let a := v i
  let b' := v j
  let u := espOn v s 2
  let t := espOn v s 3
  have one : espOn v s 1=1 := by simpa [espOn,powersetCard_one] using mass
  have hj : j∈r := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have split (k : ℕ) : espOn v r (k+1)=espOn v s (k+1)+b'*espOn v s k := by
    simpa only [insert_erase hj] using esp_insert v (notMem_erase j r) k
  have outer (k : ℕ) : elementary v (k+1)=espOn v r (k+1)+a*espOn v r k := by
    simpa only [insert_erase (mem_univ i)] using esp_insert v (notMem_erase i univ) k
  have f1 : espOn v r 1=b'+1 := by rw [split 0,one,show espOn v s 0=1 by simp [espOn]]; ring
  have f2 : espOn v r 2=b'+u := by rw [split 1,one]; dsimp [u]; ring
  have f3 : espOn v r 3=b'*u+t := by rw [split 2]; dsimp [u,t]; ring
  have e2 : elementary v 2=(b'+1)*a+(b'+u) := by rw [outer 1,f2,f1]; ring
  have e3 : elementary v 3=(b'+u)*a+(b'*u+t) := by rw [outer 2,f3,f2]; ring
  have yh : y v 2=3*((b'+u)*a+(b'*u+t))/((b'+1)*a+(b'+u)) := by
    rw [y,e2,e3]
    norm_num
  dsimp only
  change (y v 2/3)*(a*b'+a+b'+u)=a*b'+(a+b')*u+t
  rw [yh]
  have up : 0≤u := sum_nonneg (fun _ _ => prod_nonneg (fun q _ => (vp q).le))
  have ap : 0<a := vp _
  have bp : 0<b' := vp _
  have dp : 0<(b'+1)*a+(b'+u) := by positivity
  field_simp [dp.ne'];ring

theorem normalized_waterfilled_upper {r : ℕ} (v : Fin (2+(r+3))→ℝ)
    (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i : Fin (r+3),v (i.natAdd 2)=1)
    (N : ℝ) (N1 : 1≤N) (size : (r:ℝ)≤N)
    (a₀ j₀ f₀ : ℝ) (al : a₀≤v ((0:Fin (r+3)).natAdd 2)) (jl : j₀≤v ((1:Fin (r+3)).natAdd 2))
    (fl : f₀≤v ((2:Fin (r+3)).natAdd 2)) :
    let c := waterfilledTail N a₀ j₀ f₀
    let a := v ((0:Fin 2).castAdd (r+3))
    let b := v ((1:Fin 2).castAdd (r+3))
    let u := elementary (fun i : Fin (r+3) => v (i.natAdd 2)) 2
    u≤c.U N ∧ y v 2≤3*finiteQuot b (b/a) (c.U N) (c.V N) := by
  let w := fun i : Fin (r+3) => v (i.natAdd 2)
  let p : Fin 4↪Fin (2+(r+3)) := Fin.castLEEmb (by omega)
  let f : Fin (r+3)↪Fin (2+(r+3)) := ⟨fun i => i.natAdd 2,by
    intro i j e
    apply Fin.ext
    have h := congrArg Fin.val e
    change 2+i.val=2+j.val at h
    omega⟩
  have tail : (univ.erase (p 0)).erase (p 1)=univ.map f := by
    ext i
    rw [mem_map]
    constructor
    · intro h
      have h1 := (mem_erase.mp h).1
      have h0 := (mem_erase.mp (mem_erase.mp h).2).1
      have h1' : i.val≠1 := fun h => h1 (Fin.ext h)
      have h0' : i.val≠0 := fun h => h0 (Fin.ext h)
      refine ⟨⟨i.val-2,by omega⟩,mem_univ _,Fin.ext ?_⟩
      change 2+(i.val-2)=i.val
      omega
    · rintro ⟨j,_,rfl⟩
      refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_univ _⟩⟩ <;> intro h
      · have e := congrArg Fin.val h
        change 2+j.val=1 at e
        omega
      · have e := congrArg Fin.val h
        change 2+j.val=0 at e
        omega
  have mass' : ∑ i∈(univ.erase (p 0)).erase (p 1),v i=1 := by
    rw [tail,sum_map]; exact mass
  have mom (k : ℕ) : espOn v ((univ.erase (p 0)).erase (p 1)) k =
      elementary (fun i : Fin (r+3) => v (i.natAdd 2)) k := by
    unfold espOn elementary
    rw [tail,powersetCard_map,sum_map]
    apply sum_congr rfl
    intro I _
    change (∏ i∈I.map f,v i)=_
    rw [prod_map]
    rfl
  let a := v (p 0)
  let b := v (p 1)
  let q := y v 2/3
  let H := a+b
  let c := waterfilledTail N a₀ j₀ f₀
  let u := elementary w 2
  let t := elementary w 3
  have ap : 0<a := vp _
  have bp : 0<b := vp _
  have wo : Antitone w := fun _ _ h => ord (Nat.add_le_add_left h _)
  have maxw : w 0≤b := ord (by change (1:ℕ)≤2+0;omega)
  have ab : b≤a := ord (by change (0:ℕ)≤1;omega)
  have y3 := direct_normalized_mean (r:=1) v vp mass
  norm_num at y3
  change y v 2≤3*(b+1/2)/(b+1) at y3
  have q1 : q≤1 := by
    have ym := y3.trans (show 3*(b+1/2)/(b+1)≤3 by rw [div_le_iff₀ (by positivity)];linarith)
    dsimp [q];linarith only [ym]
  have hcap : 2*b≤H := by dsimp [H];linarith only [ab]
  obtain ⟨sq,cubic⟩ := waterfilled_moment_comparison w (fun _ => (vp _).le) wo mass N N1 size a₀ j₀ f₀ al jl fl b H q bp.le maxw hcap q1
  have ne : p 0≠p 1 := by simp [p.injective.eq_iff]
  have eq := exact_pair_dpp_mass v vp (p 0) (p 1) ne mass'
  dsimp only at eq
  rw [mom 2,mom 3] at eq
  change q*(a*b+a+b+u)=a*b+(a+b)*u+t at eq
  change t+(H-q)*u≤c.V N+(H-q)*c.U N at cubic
  change u≤c.U N ∧ y v 2≤3*finiteQuot b (b/a) (c.U N) (c.V N)
  refine ⟨sq,?_⟩
  have up : 0≤u := sum_nonneg (fun _ _ => prod_nonneg (fun _ _ => (vp _).le))
  have U0 : 0≤c.U N := up.trans sq
  have pos : 0<a*b+a+b+c.U N := by positivity
  have bound : q≤(a*b+(a+b)*c.U N+c.V N)/(a*b+a+b+c.U N) := (le_div_iff₀ pos).mpr (by
    dsimp only [H] at cubic;nlinarith only [eq,cubic])
  have form : (a*b+(a+b)*c.U N+c.V N)/(a*b+a+b+c.U N)=finiteQuot b (b/a) (c.U N) (c.V N) := by
    unfold finiteQuot
    field_simp [ap.ne'];ring
  rw [form] at bound
  dsimp [q] at bound
  linarith only [bound]

end
end VolumePaper.PairEnd

