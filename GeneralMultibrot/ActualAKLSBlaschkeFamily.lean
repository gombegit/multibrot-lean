/- The genuine compact connected normalized degree-d unicritical
Blaschke family and joint continuity of its complete physical
annular inverse parametrizations. -/
module
public import GeneralMultibrot.ActualAKLSBlaschkeCollar
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate
open GeneralMultibrot.UnboundedA2 GeneralMultibrot.ActualAKLSBlaschkeCollar
namespace GeneralMultibrot.ActualAKLSBlaschkeFamily
set_option maxHeartbeats 3500000

abbrev ReturnParams (p:ℝ):Set (ℂ × ℂ):=closedBall (0:ℂ) p ×ˢ sphere (0:ℂ) 1
abbrev familyCollar (d:ℕ)(p:ℝ)(i:ReturnParams p)(w:ℂ):ℂ:=
  markedCollar d i.1.1 i.1.2 w

lemma returnParams_compact (p:ℝ):IsCompact (ReturnParams p):=
  (isCompact_closedBall (0:ℂ) p).prod (isCompact_sphere (0:ℂ) 1)

lemma returnParams_connected {p:ℝ}(hp:0 ≤ p):IsConnected (ReturnParams p):=
  ((convex_closedBall (0:ℂ) p).isConnected ⟨0,mem_closedBall_self hp⟩).prod
    (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0:ℂ) (by norm_num : 0≤(1:ℝ)))

lemma familyParam_critical_norm {p:ℝ}(i:ReturnParams p):‖i.1.1‖ ≤ p:=
  mem_closedBall_zero_iff.1 i.2.1
lemma familyParam_unit (p:ℝ)(i:ReturnParams p):‖i.1.2‖=1:=
  mem_sphere_zero_iff_norm.1 i.2.2

theorem actual_familyCollar_holo {d:ℕ}(hd:0 < d){p:ℝ}(hp:0 ≤ p)(hp₁:p < 1)
    (i:ReturnParams p):DifferentiableOn ℂ (familyCollar d p i) (collarDomain d (p^d)):=
  actual_marked_collar_holomorphic hd (pow_nonneg hp _) (pow_lt_one₀ hp hp₁ hd.ne')
    (pow_le_pow_left₀ (norm_nonneg _) (familyParam_critical_norm i) d) (familyParam_unit p i)

theorem actual_familyCollar_inj {d:ℕ}(hd:0 < d){p:ℝ}(hp:0 ≤ p)(hp₁:p < 1)
    (i:ReturnParams p):InjOn (familyCollar d p i) (collarDomain d (p^d)):=
  actual_marked_collar_injective hd (pow_nonneg hp _) (pow_lt_one₀ hp hp₁ hd.ne')
    (pow_le_pow_left₀ (norm_nonneg _) (familyParam_critical_norm i) d) (familyParam_unit p i)

/-- Explicit joint continuity, with the actual two right-half-plane
logarithms valid on the full product of compact parameters and the
punctured collar domain. -/
theorem actual_familyCollar_joint_continuity {d:ℕ}(hd:0 < d){p:ℝ}(hp:0 ≤ p)(hp₁:p < 1):
    ContinuousOn (fun q:ReturnParams p × ℂ=>familyCollar d p q.1 q.2)
      ((univ:Set (ReturnParams p)) ×ˢ collarDomain d (p^d)):=by
  let D:=(univ:Set (ReturnParams p)) ×ˢ collarDomain d (p^d)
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
    have hsLT:‖s q‖ < 1:=by rw [hsn];exact pow_lt_one₀ (norm_nonneg _) hq.2.2 hd.ne'
    calc _ ≤ ‖a q‖*1:=mul_le_mul_of_nonneg_left hsLT.le (norm_nonneg _)
         _ < 1:=by simpa using (han q).trans_lt (pow_lt_one₀ hp hp₁ hd.ne')
  let v:ReturnParams p × ℂ→ℂ:=fun q=>collarPowerRoot d (u q) (η q) (w q)
  have hv:ContinuousOn v D:=by
    change ContinuousOn (fun q=>(w q/η q)*exp ((log (X q)-log (Y q))/(d:ℂ))) D
    exact ((hw.div hη hη0).continuousOn).mul
      ((((hXC.clog hX).sub (hYC.clog hY)).div_const (d:ℂ)).cexp)
  have hvlt(q:ReturnParams p × ℂ)(hq:q∈D):‖v q‖ < 1:=
    (actual_marked_collar_power hd (pow_nonneg hp d) (pow_lt_one₀ hp hp₁ hd.ne')
    (pow_le_pow_left₀ (norm_nonneg _) (huNorm q) d) (hηNorm q) hq.2).2.1
  have hU(q:ReturnParams p × ℂ):‖u q‖ < 1:=(huNorm q).trans_lt hp₁
  change ContinuousOn (fun q=>Pick.φ (-u q) (v q)) D
  exact (hv.sub hu.neg.continuousOn).div
    (continuousOn_const.sub ((continuous_conj.comp hu.neg).continuousOn.mul hv))
    (fun q hq=>Pick.den_ne (by rw [norm_neg];exact hU q) (hvlt q hq))

/-- At the reference parameter u=0, η=1 the entire collar
parametrization is the identity. -/
theorem actual_familyCollar_identity_seed {d:ℕ}(hd:0 < d){p:ℝ}(hp:0 ≤ p):
    let i:ReturnParams p:=⟨(0,1),⟨mem_closedBall_self hp,mem_sphere_zero_iff_norm.2 (by simp)⟩⟩
    ∀w:ℂ,familyCollar d p i w=w:=by
  intro i w
  simp [familyCollar,i,markedCollar,collarPowerRoot,Pick.φ,zero_pow hd.ne']

end GeneralMultibrot.ActualAKLSBlaschkeFamily
