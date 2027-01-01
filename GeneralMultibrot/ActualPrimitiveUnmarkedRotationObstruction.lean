/- The bare pointwise hybrid return cannot identify a unique actual
model parameter for d≥3. Rotation ambiguity remains *within* the
same original physical return, not just among distinct primitive
center classes. -/
module
public import GeneralMultibrot.ActualPrimitiveBoundaryLabelNonzero
public import GeneralMultibrot.PowerCovering
public import GeneralMultibrot.ActualLittleReturnStraightening
@[expose] public section
noncomputable section
open Set Function Metric Complex
open GeneralMultibrot GeneralMultibrot.PowerCovering
open GeneralMultibrot.ActualPrimitiveBoundaryLabelNonzero
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualPrimitiveUnmarkedRotationObstruction

theorem nonidentity_return_model_rotation {d:ℕ}(hd:3≤d):
    ∃ω:ℂ,ω^(d-1)=1∧ω≠1:=by
  by_contra! h
  let R:Type:={z:ℂ // z^(d-1)=1}
  let x:R:=⟨1,one_pow _⟩
  letI :Subsingleton R:=⟨fun a b=>Subtype.ext ((h a.1 a.2).trans (h b.1 b.2).symm)⟩
  have hc:Nat.card R=1:=Nat.card_of_subsingleton x
  have hc':Nat.card R=d-1:=powerFiber_natCard (d-1) (by omega) 1 one_ne_zero
  omega

theorem actual_rotated_models_conjugate {d:ℕ}(hd:2≤d){ω:ℂ}
    (hω:ω^(d-1)=1)(a z:ℂ):
    criticalIter d (ω*a) (ω*z)=ω*criticalIter d a z:=by
  have hωd:ω^d=ω:=by
    rw[show d=(d-1)+1 by omega,pow_succ,hω,one_mul]
  simp only[criticalIter,mul_pow,hωd,mul_add]

/-- The very same actual return with the very same physical critical
mark admits a rotated unmarked straightening. The rotation preserves
local injectivity, continuity, and differentiability, while leaving
the physical return domain untouched. -/
theorem actual_unmarked_return_rotates {d p:ℕ}(hd:2≤d){c a ω:ℂ}
    (hω:ω^(d-1)=1)(L:LittleReturn d c p)
    {J:ℂ→ℂ}{V:Set ℂ}
    (hJ0:J 0=0)(hJi:InjOn J L.V)(hJc:ContinuousOn J L.V)
    (hConj:∀z∈V,J ((criticalIter d c)^[p] z)=criticalIter d a (J z)):
    ∃J':ℂ→ℂ,J' 0=0∧InjOn J' L.V∧ContinuousOn J' L.V∧
      (∀z∈V,J' ((criticalIter d c)^[p] z)=criticalIter d (ω*a) (J' z))∧
      (∀z,J' z=ω*J z):=by
  have hω0:ω≠0:=by
    intro h
    rw[h,zero_pow (by omega:d-1≠0)] at hω
    exact zero_ne_one hω
  refine ⟨fun z=>ω*J z,by simp[hJ0],?_,hJc.const_mul _,?_,fun _=>rfl⟩
  · intro u hu v hv he
    exact hJi hu hv (mul_left_cancel₀ hω0 he)
  · intro z hz
    change ω*J ((criticalIter d c)^[p] z)=criticalIter d (ω*a) (ω*J z)
    rw[hConj z hz,actual_rotated_models_conjugate hd hω]

/-- Explicit distinct connected model parameters, both in the quarter
disk, with a global conformal rotation conjugacy. This insufficiency
occurs for each d≥3. -/
theorem actual_distinct_connected_unmarked_models {d:ℕ}(hd:3≤d):
    ∃a b ω:ℂ,a∈multibrotSet d∧b∈multibrotSet d∧a≠b∧
      ω^(d-1)=1∧ω≠1∧ω≠0∧b=ω*a∧
      (∀z,criticalIter d b (ω*z)=ω*criticalIter d a z):=by
  obtain ⟨ω,hω,hω1⟩:=nonidentity_return_model_rotation hd
  let a:ℂ:=1/8
  let b:ℂ:=ω*a
  have hωN:‖ω‖=1:=Complex.norm_eq_one_of_pow_eq_one hω (by omega)
  have haB:a∈ball (0:ℂ) (1/4):=by norm_num[a,mem_ball_zero_iff]
  have hbB:b∈ball (0:ℂ) (1/4):=by
    rw[mem_ball_zero_iff]
    dsimp[b]
    rw[norm_mul,hωN,one_mul]
    exact mem_ball_zero_iff.1 haB
  have ha0:a≠0:=by norm_num[a]
  have hne:a≠b:=by
    intro he
    have he':1*a=ω*a:=by simpa[b] using he
    exact hω1 (mul_right_cancel₀ ha0 he').symm
  have hω0:ω≠0:=norm_ne_zero_iff.mp (by rw[hωN];norm_num)
  exact ⟨a,b,ω,actual_small_parameter_ball d (by omega) haB,
    actual_small_parameter_ball d (by omega) hbB,hne,hω,hω1,hω0,rfl,
    actual_rotated_models_conjugate (by omega) hω a⟩

end GeneralMultibrot.ActualPrimitiveUnmarkedRotationObstruction
