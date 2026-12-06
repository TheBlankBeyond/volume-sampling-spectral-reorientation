import VolumePaper.PairEndIntegerWaterGrid

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact

def WaterGrid.squares (g : WaterGrid) (n : ℕ) : ℤ := g.x^2+g.j^2+g.f^2+(n:ℤ)*g.t^2
def WaterGrid.cubes (g : WaterGrid) (n : ℕ) : ℤ := g.x^3+g.j^3+g.f^3+(n:ℤ)*g.t^3
def WaterGrid.secondNumerator (g : WaterGrid) (n : ℕ) : ℤ := S*(g.scale^2-g.squares n)
def WaterGrid.thirdNumerator (g : WaterGrid) (n : ℕ) : ℤ := S*(g.scale^3-3*g.scale*g.squares n+2*g.cubes n)

def integralFiveMoments (n : ℕ) (B : Box) (f : ℤ) : Moments :=
  let g := integerWaterGrid n B.a0 B.j0 f
  let u := g.secondNumerator n
  ⟨u/(2*g.scale^2),updiv u (2*g.scale^2),updiv (g.thirdNumerator n) (6*g.scale^3)⟩

private theorem floor_quot (a b : ℤ) (p : 0≤b) : ⌊(a:ℚ)/(b:ℚ)⌋=a/b := by
  lift b to ℕ using p
  simpa only [Int.cast_natCast,Int.floor_intCast] using Int.floor_div_natCast (a:ℚ) b

private theorem ceil_quot (a b : ℤ) (p : 0≤b) : ⌈(a:ℚ)/(b:ℚ)⌉=updiv a b := by
  have e := floor_quot (-a) b p
  rw [Int.cast_neg,neg_div,Int.floor_neg] at e
  dsimp only [updiv]
  omega

theorem integral_five_moments_eq (d : ℕ) (positive : 0<d) (B : Box) (f : ℤ) :
    integralFiveMoments d B f=fiveMoments d B f := by
  let g := integerWaterGrid d B.a0 B.j0 f
  let a := ratUnit B.a0
  let j := ratUnit B.j0
  let v := ratUnit f
  let x := max (max (max a j) v) (1/((d:ℚ)+3))
  let y := max (max j v) ((1-x)/((d:ℚ)+2))
  let z := max v ((1-x-y)/((d:ℚ)+1))
  let t := (1-x-y-z)/(d:ℚ)
  let sq := x^2+y^2+z^2+(d:ℚ)*t^2
  let cu := x^3+y^3+z^3+(d:ℚ)*t^3
  obtain ⟨sp,xx,yy,zz,tt⟩ := integer_water_coordinates d positive B.a0 B.j0 f
  change 0<g.scale at sp
  change x=(g.x:ℚ)/g.scale at xx
  change y=(g.j:ℚ)/g.scale at yy
  change z=(g.f:ℚ)/g.scale at zz
  change t=(g.t:ℚ)/g.scale at tt
  have gs : (0:ℚ)<g.scale := by exact_mod_cast sp
  have e1 : (1-sq)/2*(S:ℚ)=(g.secondNumerator d:ℚ)/(2*g.scale^2:ℤ) := by
    dsimp only [sq,WaterGrid.secondNumerator,WaterGrid.squares]
    rw [xx,yy,zz,tt]
    push_cast;field_simp <;> ring
  have e2 : (1-3*sq+2*cu)/6*(S:ℚ)=(g.thirdNumerator d:ℚ)/(6*g.scale^3:ℤ) := by
    dsimp only [sq,cu,WaterGrid.thirdNumerator,WaterGrid.squares,WaterGrid.cubes]
    rw [xx,yy,zz,tt]
    push_cast;field_simp <;> ring
  have pd : (0:ℤ)≤2*g.scale^2 := by positivity
  have pc : (0:ℤ)≤6*g.scale^3 := by positivity
  change ⟨_,_,_⟩=(⟨⌊(1-sq)/2*(S:ℚ)⌋,⌈(1-sq)/2*(S:ℚ)⌉,⌈(1-3*sq+2*cu)/6*(S:ℚ)⌉⟩:Moments)
  rw [e1,e2,floor_quot _ _ pd,ceil_quot _ _ pd,ceil_quot _ _ pc]

end VolumePaper.PairEnd.DirectCover.FiniteCompact
