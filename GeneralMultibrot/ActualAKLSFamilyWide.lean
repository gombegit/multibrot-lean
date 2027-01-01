/- Actual joint open neighborhood of the full compact marked
degree-d Blaschke collar family. All logarithmic and Möbius
denominators are concrete, and the domain contains the whole
closed collar through the unit circle. -/
module
public import GeneralMultibrot.ActualAKLSBlaschkeFamily
public import GeneralMultibrot.ActualAKLSExtendedBlaschke

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate
open GeneralMultibrot.UnboundedA2 GeneralMultibrot.ActualAKLSBlaschkeCollar
open GeneralMultibrot.ActualAKLSExtendedBlaschke GeneralMultibrot.ActualAKLSBlaschkeFamily
namespace GeneralMultibrot.ActualAKLSFamilyWide
set_option maxHeartbeats 3500000

def wideFamilyRegion (d:ℕ)(p:ℝ):Set (ReturnParams p × ℂ):=
  {q|q.2∈extendedDomain d (p^d) q.1.1.1 q.1.1.2}

theorem actual_familyWideRoot_joint_continuity {d:ℕ}(hd:0 < d){p:ℝ}(hp:0 ≤ p)(hp₁:p < 1):
    ContinuousOn (fun q:ReturnParams p × ℂ=>collarPowerRoot d q.1.1.1 q.1.1.2 q.2)
      ((univ:Set (ReturnParams p)) ×ˢ wideDomain d (p^d)):=by
  let D:=(univ:Set (ReturnParams p)) ×ˢ wideDomain d (p^d)
  let u:ReturnParams p × ℂ→ℂ:=fun q=>q.1.1.1
  let η:ReturnParams p × ℂ→ℂ:=fun q=>q.1.1.2
  let w:ReturnParams p × ℂ→ℂ:=Prod.snd
  have hu:Continuous u:=continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hη:Continuous η:=continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  have hw:Continuous w:=continuous_snd
  have hηNorm(q:ReturnParams p × ℂ):‖η q‖=1:=familyParam_unit p q.1
  have huNorm(q:ReturnParams p × ℂ):‖u q‖ ≤ p:=familyParam_critical_norm q.1
  have hη0(q:ReturnParams p × ℂ):η q ≠ 0:=norm_ne_zero_iff.1 ((hηNorm q).trans_ne one_ne_zero)
  let a:ReturnParams p × ℂ→ℂ:=fun q=>(-u q)^d
  let s:ReturnParams p × ℂ→ℂ:=fun q=>(w q/η q)^d
  have ha:Continuous a:=hu.neg.pow d
  have hs:Continuous s:=(hw.div hη hη0).pow d
  have hsn(q:ReturnParams p × ℂ):‖s q‖=‖w q‖^d:=by dsimp [s];rw [norm_pow,norm_div,hηNorm,div_one]
  have han(q:ReturnParams p × ℂ):‖a q‖ ≤ p^d:=by
    dsimp [a];rw [norm_pow,norm_neg]
    exact pow_le_pow_left₀ (norm_nonneg _) (huNorm q) d
  have hs0(q:ReturnParams p × ℂ)(hq:q∈D):s q ≠ 0:=
    norm_ne_zero_iff.1 (ne_of_gt ((pow_nonneg hp d).trans_lt (hq.2.1.trans_eq (hsn q).symm)))
  let X:ReturnParams p × ℂ→ℂ:=fun q=>1+a q/s q
  let Y:ReturnParams p × ℂ→ℂ:=fun q=>1+conj (a q)*s q
  have hXC:ContinuousOn X D:=continuousOn_const.add (ha.continuousOn.div hs.continuousOn hs0)
  have hYC:ContinuousOn Y D:=continuousOn_const.add ((continuous_conj.comp ha).continuousOn.mul hs.continuousOn)
  have hX(q:ReturnParams p × ℂ)(hq:q∈D):X q∈slitPlane:=by
    apply Or.inl
    apply one_add_re_pos_of_norm_lt
    rw [norm_div,div_lt_one (norm_pos_iff.2 (hs0 q hq)),hsn]
    exact (han q).trans_lt hq.2.1
  have hY(q:ReturnParams p × ℂ)(hq:q∈D):Y q∈slitPlane:=by
    apply Or.inl
    apply one_add_re_pos_of_norm_lt
    rw [norm_mul,norm_conj]
    rw [hsn]
    exact (mul_le_mul_of_nonneg_right (han q) (pow_nonneg (norm_nonneg q.2) d)).trans_lt hq.2.2
  let v:ReturnParams p × ℂ→ℂ:=fun q=>collarPowerRoot d (u q) (η q) (w q)
  have hv:ContinuousOn v D:=by
    change ContinuousOn (fun q=>(w q/η q)*exp ((log (X q)-log (Y q))/(d:ℂ))) D
    exact ((hw.div hη hη0).continuousOn).mul
      ((((hXC.clog hX).sub (hYC.clog hY)).div_const (d:ℂ)).cexp)
  exact hv

/-- The joint extended domain is open and the actual collar
expression is jointly continuous there. -/
theorem actual_wideFamily_open_cont {d:ℕ}(hd:0 < d){p:ℝ}(hp:0 ≤ p)(hp₁:p < 1):
    IsOpen (wideFamilyRegion d p)∧
    ContinuousOn (fun q:ReturnParams p × ℂ=>familyCollar d p q.1 q.2) (wideFamilyRegion d p):=by
  let D:=(univ:Set (ReturnParams p)) ×ˢ wideDomain d (p^d)
  let u:ReturnParams p × ℂ→ℂ:=fun q=>q.1.1.1
  let v:ReturnParams p × ℂ→ℂ:=fun q=>collarPowerRoot d (u q) q.1.1.2 q.2
  have hu:Continuous u:=continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hv:ContinuousOn v D:=actual_familyWideRoot_joint_continuity hd hp hp₁
  let Q:ReturnParams p × ℂ→ℂ:=fun q=>1-conj (-u q)*v q
  have hQ:ContinuousOn Q D:=continuousOn_const.sub ((continuous_conj.comp hu.neg).continuousOn.mul hv)
  have hDo:IsOpen D:=isOpen_univ.prod ((isOpen_lt continuous_const (continuous_norm.pow d)).inter
    (isOpen_lt (continuous_const.mul (continuous_norm.pow d)) continuous_const))
  have hEq:wideFamilyRegion d p=D∩Q⁻¹'({0}:Set ℂ)ᶜ:=by
    ext q
    change (_∧_)↔((q.1∈(univ:Set (ReturnParams p))∧q.2∈wideDomain d (p^d))∧_)
    simp [Q,u,v]
  have hO:IsOpen (wideFamilyRegion d p):=by
    rw [hEq]
    exact hQ.isOpen_inter_preimage hDo isClosed_singleton.isOpen_compl
  refine ⟨hO,?_⟩
  have hSub:wideFamilyRegion d p⊆D:=fun q hq=>⟨mem_univ _,hq.1⟩
  change ContinuousOn (fun q=>Pick.φ (-u q) (v q)) (wideFamilyRegion d p)
  unfold Pick.φ
  exact ((hv.mono hSub).sub hu.neg.continuousOn).div (hQ.mono hSub) (fun q hq=>hq.2)

/-- Any full closed compact ring strictly outside p is contained
in the open joint extended domain for every true family parameter. -/
theorem actual_fullFamily_ring_subset {d:ℕ}(hd:0 < d){p s:ℝ}(hp:0 ≤ p)(hps:p < s)(hs:s < 1):
    (univ:Set (ReturnParams p)) ×ˢ {w:ℂ|s ≤ ‖w‖∧‖w‖ ≤ 1}⊆wideFamilyRegion d p:=by
  intro q hq
  have hp₁:p < 1:=hps.trans hs
  have hu:=familyParam_critical_norm q.1
  have hθ:=familyParam_unit p q.1
  have hw:p^d < ‖q.2‖^d:=pow_lt_pow_left₀ (hps.trans_le hq.2.1) hp hd.ne'
  exact (actual_closed_collar_covered hd (pow_nonneg hp d) (pow_lt_one₀ hp hp₁ hd.ne')
    (pow_le_pow_left₀ (norm_nonneg _) hu d) hθ hw hq.2.2).1

end GeneralMultibrot.ActualAKLSFamilyWide
