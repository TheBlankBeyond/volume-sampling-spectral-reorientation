import VolumePaper.PairEndFiniteFourMean

namespace VolumePaper.PairEnd
open Finset VolumePaper.Model VolumePaper.Diffuse
open scoped BigOperators Classical
noncomputable section

def finiteU (N A J : ℝ) := (1-A^2-J^2-(1-A-J)^2/N)/2
def finiteV (N A J : ℝ) :=
  let R := 1-A-J
  A*J*R+(A+J)*(N-1)*R^2/(2*N)+(N-1)*(N-2)*R^3/(6*N^2)

theorem finite_normalized_mean_upper {n : ℕ} (hn : 4≤n) (v : Fin n→ℝ) (vp : ∀i,0<v i)
    (p : Fin 4 ↪ Fin n) (N : ℝ) (N1 : 2≤N) :
    let s := (((univ.erase (p 0)).erase (p 1)).erase (p 2)).erase (p 3)
    let a := v (p 0)
    let b := v (p 1)
    let A := v (p 2)
    let J := v (p 3)
    let U := finiteU N A J
    let V := finiteV N A J
    let h := b/a
    (s.card:ℝ)≤N → (∀i∈s,v i≤a+b+A+J) → A+J+∑i∈s,v i=1 →
      y v 2≤3*(b*(b+U)+h*(b*U+V))/(b*(b+1)+h*(b+U)) := by
  let s := (((univ.erase (p 0)).erase (p 1)).erase (p 2)).erase (p 3)
  let R := ∑i∈s,v i
  let a := v (p 0)
  let b := v (p 1)
  let A := v (p 2)
  let J := v (p 3)
  let U := finiteU N A J
  let V := finiteV N A J
  let u := (N-1)*R^2/(2*N)
  let t := (N-2)*R/(3*N)*u
  dsimp only
  intro size ordered mass
  change A+J+R=1 at mass
  have rp : 0≤R := sum_nonneg (fun i _ => (vp i).le)
  have ap : 0<a := vp _
  have bp : 0<b := vp _
  have Ap : 0<A := vp _
  have Jp : 0<J := vp _
  have np : 0<N := by linarith only [N1]
  have n0 : 0≤N-1 := by linarith only [N1]
  have up : 0≤u := by dsimp [u]; positivity
  have rem : 1-A-J=R := by linarith only [mass]
  have ue : U=A*J+(A+J)*R+u := by
    dsimp only [U,finiteU,u]
    rw [rem]
    field_simp [np.ne']
    have h := congrArg (fun z : ℝ => N*z^2) mass
    nlinarith only [h]
  have ve : V=A*J*R+(A+J)*u+t := by
    dsimp only [V,finiteV,t,u]
    rw [rem]
    field_simp [np.ne']
    ring
  have Up : 0<U := ue ▸ by positivity
  let c := a+b+A+J
  let d := a*b+(a+b)*(A+J)+A*J
  let e := a*b*(A+J)+(a+b)*A*J
  have low := finite_four_atom_upper_mean hn v vp p N (by linarith only [N1]) size ordered
  change y v 2≤3*(e+d*R+c*u+t)/(d+c*R+u) at low
  have num : e+d*R+c*u+t=a*b+(a+b)*U+V := by
    dsimp only [d,e,c]
    rw [ue,ve]
    nlinarith only [congrArg (fun z => a*b*z) mass]
  have den : d+c*R+u=a*b+a+b+U := by
    dsimp only [d,c]
    rw [ue]
    nlinarith only [congrArg (fun z => (a+b)*z) mass]
  apply low.trans_eq
  rw [num,den]
  change 3*(a*b+(a+b)*U+V)/(a*b+a+b+U)=3*(b*(b+U)+(b/a)*(b*U+V))/(b*(b+1)+(b/a)*(b+U))
  field_simp [ap.ne']
  ring

end
end VolumePaper.PairEnd
