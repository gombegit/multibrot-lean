/-
Entire map with degree-d growth, one singleton fiber, and true d-fold
regular fiber is necessarily lam(z-u)^d+v. This is the exact algebraic
end of normalized principal straightening.
-/
module
public import GeneralMultibrot.RigidityGlobalTransfer

@[expose] public section
open Set Filter Topology Metric Complex Function Polynomial Asymptotics
open scoped Polynomial
open GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.PowerCovering
noncomputable section
namespace GeneralMultibrot.EntireUnicriticalShape
set_option maxHeartbeats 1000000

theorem translated_ratio_one (u:ℂ) :
    Tendsto (fun z:ℂ=>(z+u)/z) (Bornology.cobounded ℂ) (𝓝 1) := by
  have hinv := tendsto_inv₀_cobounded (α:=ℂ)
  have ht : Tendsto (fun z:ℂ=>1+u*z⁻¹) (Bornology.cobounded ℂ) (𝓝 1) := by
    simpa using ((hinv.const_mul u).const_add 1 : Tendsto (fun z:ℂ=>1+u*z⁻¹) _ _)
  apply ht.congr' 
  filter_upwards [eventually_ne_zero_cobounded] with z hz
  field_simp

/-- Entire map with normalized leading ratio and exact singleton critical
fiber has the true degree-d unicritical shape; one ordinary fiber
determines the exponent without assuming formal degree. -/
theorem entire_unicritical_shape {d:ℕ} (hd:0<d) {f:ℂ→ℂ} (hf:Differentiable ℂ f)
    {lam u v y:ℂ} (hlam:lam≠0)
    (hnorm:Tendsto (fun z:ℂ=>f z/z^d) (Bornology.cobounded ℂ) (𝓝 lam))
    (hfiber:∀z:ℂ,f z=v↔z=u) (hy:y≠v)
    (hcard:Nat.card {z:ℂ//f z=y}=d) :
    ∀z:ℂ,f z=lam*(z-u)^d+v := by
  let G : ℂ→ℂ := fun z=>f (z+u)
  have hGd : Differentiable ℂ G := hf.comp (differentiable_id.add_const u)
  have hshift := tendsto_homeomorph_cobounded (Homeomorph.addRight u)
  have hGnorm : Tendsto (fun z:ℂ=>G z/z^d) (Bornology.cobounded ℂ) (𝓝 lam) := by
    have h1 := hnorm.comp hshift
    have h2 := (translated_ratio_one u).pow d
    have ht : Tendsto (fun z:ℂ=>f (z+u)/(z+u)^d*((z+u)/z)^d) (Bornology.cobounded ℂ) (𝓝 lam) := by
      simpa using h1.mul h2
    refine ht.congr' ?_
    filter_upwards [eventually_ne_zero_cobounded,hshift.eventually eventually_ne_zero_cobounded] with z hz hzu
    change f (z+u)/(z+u)^d*((z+u)/z)^d=_
    rw [div_pow]
    change z+u≠0 at hzu
    field_simp [hzu] <;> rfl
  have hBig : G =O[Bornology.cobounded ℂ] (fun z=>z^d) :=
    isBigO_of_div_tendsto_nhds (eventually_ne_zero_cobounded.mono (fun z hz h=>False.elim (pow_ne_zero _ hz h))) lam hGnorm
  obtain ⟨P,_,hP⟩ := hGd.exists_eq_polynomial_eval_of_isBigO_pow hBig
  let Q : ℂ[X] := P-C v
  have hQeval : ∀z:ℂ,Q.eval z=G z-v := by
    intro z
    change (P-C v).eval z=_
    rw [eval_sub,eval_C,hP]
  have hQroot : ∀z:ℂ,Q.IsRoot z↔z=0 := by
    intro z
    rw [IsRoot.def,hQeval,sub_eq_zero]
    change f (z+u)=v↔z=0
    rw [hfiber]
    constructor <;> intro he <;> linear_combination he
  have hQnz : Q≠0 := fun he=>one_ne_zero ((hQroot 1).1 (by simp [he]))
  let n := Q.natDegree
  let a := Q.leadingCoeff
  have ha : a≠0 := leadingCoeff_ne_zero.mpr hQnz
  have hroots : Q.roots=Multiset.replicate Q.roots.card (0:ℂ) :=
    Multiset.eq_replicate_card.mpr (fun z hz=>(hQroot z).mp ((mem_roots hQnz).mp hz))
  have hQform : Q=C a*X^n := by
    calc Q=C Q.leadingCoeff*(Q.roots.map (X-C ·)).prod := (IsAlgClosed.splits Q).eq_prod_roots
      _=C a*X^Q.roots.card := by rw [hroots,Multiset.map_replicate,Multiset.prod_replicate,C_0,sub_zero,Multiset.card_replicate]
      _=_ := by rw [←(IsAlgClosed.splits Q).natDegree_eq_card_roots]
  have hGform : ∀ z:ℂ,G z=a*z^n+v := by
    intro z
    have he := congrArg (Polynomial.eval z) hQform
    rw [hQeval,eval_mul,eval_C,eval_pow,eval_X] at he
    linear_combination he
  have hnpos : 0<n := by
    by_contra! h
    have hn0 : n=0 := by omega
    have he := congrArg (Polynomial.eval 0) hQform
    rw [show Q.eval 0=0 from (hQroot 0).mpr rfl,eval_mul,eval_C,eval_pow,eval_X,hn0,pow_zero,mul_one] at he
    exact ha he.symm
  let e1 : {z:ℂ//f z=y} ≃ {z:ℂ//G z=y} :=
    { toFun := fun z=>⟨z.val-u,by change f (z.val-u+u)=y; simpa using z.property⟩
      invFun := fun z=>⟨z.val+u,z.property⟩
      left_inv := fun z=>Subtype.ext (by simp)
      right_inv := fun z=>Subtype.ext (by simp) }
  let e2 : {z:ℂ//G z=y} ≃ {z:ℂ//z^n=(y-v)/a} :=
    Equiv.subtypeEquivRight (by intro z; rw [hGform,eq_div_iff ha,mul_comm (z^n) a,eq_sub_iff_add_eq])
  have hcard' := Nat.card_congr (e1.trans e2)
  rw [hcard,powerFiber_natCard n hnpos ((y-v)/a) (div_ne_zero (sub_ne_zero.mpr hy) ha)] at hcard'
  have hn : n=d := hcard'.symm
  have hlim : Tendsto (fun z:ℂ=>G z/z^d) (Bornology.cobounded ℂ) (𝓝 a) := by
    have hp := (tendsto_inv₀_cobounded (α:=ℂ)).comp (tendsto_pow_cobounded_cobounded (α:=ℂ) hd.ne')
    have ht : Tendsto (fun z:ℂ=>a+v*(z^d)⁻¹) (Bornology.cobounded ℂ) (𝓝 a) := by
      have hp' : Tendsto (fun z:ℂ=>(z^d)⁻¹) _ (𝓝 0) := hp.congr fun _=>rfl
      simpa using (hp'.const_mul v).const_add a
    refine ht.congr' ?_
    filter_upwards [eventually_ne_zero_cobounded] with z hz
    rw [hGform,hn]
    field_simp
  have halam := tendsto_nhds_unique hlim hGnorm
  intro z
  have he := hGform (z-u)
  change f (z-u+u)=a*(z-u)^n+v at he
  simpa [hn,halam] using he

end GeneralMultibrot.EntireUnicriticalShape
