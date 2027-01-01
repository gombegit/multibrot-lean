/- True uniform QC collars agree with the FULL closed annular
degree-d inverse sections, including a neighborhood of the unit
circle. This is the stronger input needed to avoid a separate
QC sewing theorem in each favorite lift. -/
module
public import GeneralMultibrot.ActualAKLSFamilyWide
public import GeneralMultibrot.ActualAKLSCompactCollarTubing
public import GeneralMultibrot.ActualAKLSContinuousCollarFamily

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualAKLSBlaschkeFamily GeneralMultibrot.ActualAKLSBlaschkeCollar
open GeneralMultibrot.ActualAKLSExtendedBlaschke GeneralMultibrot.ActualAKLSFamilyWide
open GeneralMultibrot.ActualAKLSCompactCollarTubing GeneralMultibrot.ActualAKLSContinuousCollarFamily
namespace GeneralMultibrot.ActualAKLSFullBlaschkeTubing
set_option maxHeartbeats 4300000

/-- A single compact-domain parameter bound yields a single
radius r>s^d and uniform genuine QC ambient tubing, agreeing
with each member on an open neighborhood of s ≤ |w| ≤ 1.
The tube fixes the whole round closed r-disk. -/
theorem actual_uniform_full_Blaschke_tubing {d:ℕ}(hd:2 ≤ d)
    {p:ℝ}(hp:0 ≤ p)(hp₁:p < 1):
    ∃s∈Ioo p 1,∃r∈Ioo (s^d) 1,∃ε>0,∃Δ ≥ 1,∀i:ReturnParams p,
      ∃G:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic G b∧b.K ≤ Δ∧
        (∀w∈thickening ε {w:ℂ|s ≤ ‖w‖∧‖w‖ ≤ 1},G w=familyCollar d p i w)∧
        (∀z:ℂ,‖z‖ ≤ r→G z=z):=by
  let I:=ReturnParams p
  letI:CompactSpace I:=isCompact_iff_compactSpace.1 (returnParams_compact p)
  letI:ConnectedSpace I:=isConnected_iff_connectedSpace.1 (returnParams_connected hp)
  let m:I→ℂ→ℂ:=familyCollar d p
  let s:ℝ:=(p+1)/2
  have hs:p < s∧s < 1:=by dsimp [s];constructor <;> linarith
  have hs₀:0 < s:=hp.trans_lt hs.1
  have hsd:s^d < 1:=pow_lt_one₀ hs₀.le hs.2 (by omega)
  let C:={w:ℂ|s ≤ ‖w‖∧‖w‖ ≤ 1}
  have hC:IsCompact C:=isCompact_closedBall (0:ℂ) 1 |>.of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun w hw=>mem_closedBall_zero_iff.2 hw.2)
  let E:=wideFamilyRegion d p
  have hE: IsOpen E∧ContinuousOn (fun q:I × ℂ=>m q.1 q.2) E:=actual_wideFamily_open_cont (by omega:0 < d) hp hp₁
  let KK:=(univ:Set I) ×ˢ C
  have hKK:IsCompact KK:=isCompact_univ.prod hC
  have hKsub:KK⊆E:=actual_fullFamily_ring_subset (by omega:0 < d) hp hs.1 hs.2
  let i₀:I:=⟨(0,1),⟨mem_closedBall_self hp,mem_sphere_zero_iff_norm.2 (by simp)⟩⟩
  have hN:KK.Nonempty:=⟨(i₀,(s:ℂ)),mem_univ _,by
    change s ≤ ‖(s:ℂ)‖∧‖(s:ℂ)‖ ≤ 1
    rw [norm_real,Real.norm_of_nonneg hs₀.le];exact ⟨le_rfl,hs.2.le⟩⟩
  have hStrict(q:I × ℂ)(hq:q∈KK):s^d < ‖m q.1 q.2‖∧‖m q.1 q.2‖ ≤ 1:=by
    have hu:=familyParam_critical_norm q.1
    have hη:=familyParam_unit p q.1
    have hu₁:‖q.1.1.1‖ < 1:=hu.trans_lt hp₁
    have hw:p^d < ‖q.2‖^d:=pow_lt_pow_left₀ (hs.1.trans_le hq.2.1) hp (by omega)
    have hA:=actual_closed_collar_covered (by omega:0 < d) (pow_nonneg hp d)
      (pow_lt_one₀ hp hp₁ (by omega:d ≠ 0)) (pow_le_pow_left₀ (norm_nonneg _) hu d) hη hw hq.2.2
    have hLow:s^d ≤ ‖q.2‖^d:=pow_le_pow_left₀ hs₀.le hq.2.1 d
    refine ⟨?_,hA.2.1⟩
    by_cases hOuter:‖q.2‖=1
    · rw [hA.2.2 hOuter];exact hsd
    · have hW:=lt_of_le_of_ne hq.2.2 hOuter
      have he:=actual_marked_collar_equation (by omega:0 < d)
        (pow_nonneg hp d) (pow_lt_one₀ hp hp₁ (by omega:d ≠ 0))
        (pow_le_pow_left₀ (norm_nonneg _) hu d) hη ⟨hw,hW⟩
      have hw0:q.2 ≠ 0:=norm_ne_zero_iff.1 (ne_of_gt (hs₀.trans_le hq.2.1))
      have hM0:m q.1 q.2 ≠ 0:=by
        intro h0
        change markedCollar d q.1.1.1 q.1.1.2 q.2=0 at h0
        rw [h0,markedBlaschke_zero] at he
        exact pow_ne_zero d hw0 he.2.symm
      have hS:=actual_markedBlaschke_norm_lt hd hu₁ hη he.1 hM0
      rw [he.2,norm_pow] at hS
      exact hLow.trans_lt hS
  obtain ⟨z,hz,hmin⟩:=hKK.exists_isMinOn hN ((hE.2.mono hKsub).norm)
  let r:ℝ:=(s^d+‖m z.1 z.2‖)/2
  have hr:s^d < r∧r < 1:=by
    dsimp [r];constructor <;> linarith [(hStrict z hz).1,(hStrict z hz).2]
  let S:Set ℂ:={v:ℂ|r < ‖v‖}
  have hS:IsOpen S:=isOpen_lt continuous_const continuous_norm
  let O:=E∩(fun q:I × ℂ=>m q.1 q.2)⁻¹'S
  have hO:IsOpen O:=hE.2.isOpen_inter_preimage hE.1 hS
  have hKO:KK⊆O:=by
    intro q hq
    refine ⟨hKsub hq,?_⟩
    have hLe:‖m z.1 z.2‖ ≤ ‖m q.1 q.2‖:=hmin hq
    change r < ‖m q.1 q.2‖
    dsimp [r];linarith [(hStrict z hz).1]
  obtain ⟨τ,hτ,hτO⟩:=hKK.exists_cthickening_subset_open hO hKO
  let U:=thickening (τ*3/4) C
  let V:=thickening (τ/2) C
  let A:=cthickening (τ/4) C
  have hU:IsOpen U:=isOpen_thickening
  have hV:IsOpen V:=isOpen_thickening
  have hVb:Bornology.IsBounded V:=hC.isBounded.thickening
  have hA:IsCompact A:=hC.cthickening
  have hAV:A⊆V:=cthickening_subset_thickening' (by positivity) (by linarith) _
  have hVU:closure V⊆U:=(closure_thickening_subset_cthickening _ _).trans
    (cthickening_subset_thickening' (by positivity) (by linarith) _)
  have hTuple(i:I)(w:ℂ)(hw:w∈U):(i,w)∈O:=by
    have hh:w∈cthickening (τ*3/4) C:=thickening_subset_cthickening _ _ hw
    rw [hC.cthickening_eq_biUnion_closedBall (by positivity)] at hh
    obtain ⟨v,hv⟩:=mem_iUnion.1 hh
    obtain ⟨hvC,hwv⟩:=mem_iUnion.1 hv
    have hBase:(i,v)∈KK:=⟨mem_univ _,hvC⟩
    have hBall:(i,w)∈closedBall (i,v) τ:=by
      rw [mem_closedBall,Prod.dist_eq,dist_self,max_le_iff]
      exact ⟨hτ.le,(mem_closedBall.1 hwv).trans (by linarith)⟩
    exact hτO (closedBall_subset_cthickening hBase _ hBall)
  have hHol(i:I):DifferentiableOn ℂ (m i) U:=
    (actual_extended_collar_holo (by omega:0 < d) (pow_nonneg hp d)
      (pow_lt_one₀ hp hp₁ (by omega:d ≠ 0))
      (pow_le_pow_left₀ (norm_nonneg _) (familyParam_critical_norm i) d)
      (familyParam_unit p i)).mono (fun w hw=>(hTuple i w hw).1)
  have hInj(i:I):InjOn (m i) U:=
    (actual_extended_collar_inj (by omega:0 < d) (pow_nonneg hp d)
      (pow_lt_one₀ hp hp₁ (by omega:d ≠ 0))
      (pow_le_pow_left₀ (norm_nonneg _) (familyParam_critical_norm i) d)
      (familyParam_unit p i)).mono (fun w hw=>(hTuple i w hw).1)
  have hCont:ContinuousOn (fun q:I × ℂ=>m q.1 q.2) ((univ:Set I) ×ˢ U):=
    hE.2.mono (fun q hq=>(hTuple q.1 q.2 hq.2).1)
  have hMap(i:I):MapsTo (m i) (closure V) S:=fun w hw=>(hTuple i w (hVU hw)).2
  have hCon:=actual_holomorphic_family_c1_compact hU hVb.isCompact_closure hVU hHol hCont
  obtain ⟨b₀,hb₀⟩:=GeneralMultibrot.RigidityLocalQC.qc_affine (a:=1) one_ne_zero 0
  have hSeed:CollarExtension A S id (m i₀) b₀.K:=by
    refine ⟨(fun z=>z),b₀,by simpa using hb₀,le_rfl,?_,fun _ _=>rfl⟩
    intro w hw
    exact (actual_familyCollar_identity_seed (by omega:0 < d) hp w).symm
  obtain ⟨Δ,hΔ,hExt⟩:=actual_uniform_analytic_collar_family hU hV hVb hVU hA hAV
    hHol hInj hMap hCon i₀ b₀.K hSeed
  refine ⟨s,hs,r,hr,τ/4,by positivity,Δ,hΔ,?_⟩
  intro i
  obtain ⟨G,b,hG,hGK,hEq,hFix⟩:=hExt i
  exact ⟨G,b,hG,hGK,fun w hw=>hEq w (thickening_subset_cthickening _ _ hw),
    fun z hz=>hFix z (fun h=>not_lt_of_ge hz h)⟩

end GeneralMultibrot.ActualAKLSFullBlaschkeTubing
