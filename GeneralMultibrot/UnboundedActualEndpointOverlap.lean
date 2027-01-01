/- Actual satellite Frame endpoint overlap in the common hyperbolic
area estimate. The number of overlapping endpoints is uniformly
bounded independently of the periods and satellite denominator. -/
module
public import GeneralMultibrot.UnboundedShortenEndpointPacking
public import GeneralMultibrot.UnboundedActualFrameNearArm
public import GeneralMultibrot.UnboundedActualFrameContactPeriod
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real UpperHalfPlane
open GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedCenterGeometry GeneralMultibrot.UnboundedCenterGeometry.Data
open GeneralMultibrot.UnboundedActualArmHalfplane GeneralMultibrot.UnboundedActualPairPath
open GeneralMultibrot.UnboundedActualFrameUndo GeneralMultibrot.UnboundedActualFrameNearArm
open GeneralMultibrot.UnboundedActualHalfplaneMaps
open GeneralMultibrot.UnboundedFiniteOrbitArea GeneralMultibrot.UnboundedShortenDiskAdapter
open GeneralMultibrot.UnboundedShortenEndpointPacking
open GeneralMultibrot.CenterContactDynamics GeneralMultibrot.CenterContactClassification
namespace GeneralMultibrot.UnboundedActualEndpointOverlap
set_option maxHeartbeats 2800000
variable [Deg:CuspDegree]

lemma frame_vertex_congruence {C:ℝ} (F:Frame C) {c:ℂ} (hc:IsCenter Deg.d c F.n)
    (hContacts:∀i,F.P i 0∈phaseContacts Deg.d c F.n (idx F.n i))
    (hPeriod:∀i,ExactPeriodicPoint Deg.d c (F.P i 0) F.nm)
    {i j:ℕ} (hi:i<F.n) (hj:j<F.n) (he:F.P i 0=F.P j 0):
    (F.nm:ℤ)∣(j:ℤ)-i:=by
  have hCon0:(phaseContacts Deg.d c F.n 0).Nonempty:=⟨F.P 0 0,by simpa [idx] using hContacts 0⟩
  obtain ⟨q,g,hq,hgN,hgDiv,hRep,hQ,hCen⟩:=actual_center_contact_classification Deg.hd hc hCon0
  have hqEq:F.P 0 0=q:=by
    have hh:=hContacts 0
    simp only [idx,Int.zero_emod,Int.toNat_zero,hQ] at hh
    simpa [orbitPoint] using hh
  have hg:g=F.nm:=by
    have hh:=hPeriod 0
    rw [hqEq] at hh
    exact hq.2.symm.trans hh.2
  have idxN:∀i<F.n,idx F.n (i:ℤ)=i:=by
    intro i hi
    have hh:=idx_cast F.n_pos (i:ℤ)
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hi)] at hh
    exact_mod_cast hh
  have hm:i%F.nm=j%F.nm:=by
    by_cases hij:i=j
    · simp [hij]
    have hci:=hContacts i
    have hcj:=hContacts j
    rw [idxN i hi] at hci
    rw [idxN j hj,←he] at hcj
    rw [←hg]
    exact (hCen i j hi hj hij).1 ⟨F.P i 0,hci.1,hcj.1⟩
  exact Int.modEq_iff_dvd.1 (show (i:ℤ)≡j [ZMOD (F.nm:ℤ)] from by exact_mod_cast hm)

/-- Uniform cardinal bound for cusp ends in a physical circle-sized
neighborhood. The actual Frame quantitatively supplies cusp spacing. -/
theorem actual_frame_count_ends {C:ℝ} (hC:1≤C) (A:ℝ):
    ∃ M:ℕ,∀ F:Frame C,∀ S:Finset ℤ,∀ x:ℂ,
      (∀i∈S,∀j∈S,(F.nm:ℤ)∣j-i)→
      (∀i∈S,∀j∈S,i≠j→¬ (F.n:ℤ)∣j-i)→
      (∀i∈S,‖F.η i-x‖≤A/F.k)→S.card≤M:=by
  letI:DynamicsDegree:=⟨Deg.d,Deg.hd⟩
  obtain ⟨C',hCC',hData⟩:=data_of_frame hC
  obtain ⟨M,hM⟩:=count_ends (hC.trans hCC') A
  refine ⟨M,?_⟩
  intro F S x h1 h2 h3
  obtain ⟨D,P,hk,hnm,_,_,_,hη,_,_,_,_⟩:=hData F
  exact hM D P S x (by simpa [hnm] using h1) (by simpa [hk,hnm,Frame.n] using h2) (by simpa [hη,hk] using h3)

/-- Uniform bound on the number of actual endpoints that can be
within hyperbolic Λ of the same point when all are far beyond
log k+Λ and belong to the identical based-cover class. -/
theorem actual_frame_endpoint_overlap {C:ℝ} (hC:1≤C):
    ∃ M:ℕ,∀(F:Frame C) (c:ℂ) (hc:IsCenter Deg.d c F.n)
      (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple),
      (∀i,F.P i 0∈phaseContacts Deg.d c F.n (idx F.n i))→
      (∀i,ExactPeriodicPoint Deg.d c (F.P i 0) F.nm)→
      (∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))→
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀ (α θ s:ℕ→ℝ) (V:ℕ→ℝ→ℂ),
      (∀i<F.n,Pair Deg.d F.n Deg.hd c G (idx F.n (i:ℤ)) (α i) (θ i)∧
        End Deg.d Deg.hd c (F.P i) (T i).A (α i) (θ i) (V i))→
      ∀ Λ:ℝ,0≤Λ→∀ x:ℍ,∀ S⊆Finset.range F.n,
      (∀i∈S,Real.log F.k+Λ≤dd 0 (V i (s i)))→
      (∀i∈S,dist x (toHp (V i (s i)))≤Λ)→
      (∀i∈S,∀j∈S,F.P i 0=F.P j 0)→S.card≤M:=by
  letI:DynamicsDegree:=⟨Deg.d,Deg.hd⟩
  obtain ⟨A,B,hA,hB,hNear⟩:=actual_frame_pair_sector_near (Deg:=Deg) hC
  obtain ⟨M,hM⟩:=actual_frame_count_ends (Deg:=Deg) hC (3*A+2)
  refine ⟨M,?_⟩
  intro F c hc G T hCon hPer hT hTau α θ s V hPairs Λ hΛ x S hS hFar hClose hP
  have hlt:∀i∈S,i<F.n:=fun i hi=>Finset.mem_range.1 (hS hi)
  rw [←Finset.card_image_of_injective S (f:=fun i:ℕ=>(i:ℤ)) Nat.cast_injective]
  apply hM F _ (ycay UpperHalfPlane.I x)
  · intro i hi j hj
    obtain ⟨i,hi0,rfl⟩:=Finset.mem_image.1 hi
    obtain ⟨j,hj0,rfl⟩:=Finset.mem_image.1 hj
    exact frame_vertex_congruence F hc hCon hPer (hlt i hi0) (hlt j hj0) (hP i hi0 j hj0)
  · intro i hi j hj hij hdvd
    obtain ⟨i,hi0,rfl⟩:=Finset.mem_image.1 hi
    obtain ⟨j,hj0,rfl⟩:=Finset.mem_image.1 hj
    have hI: (i:ℤ)<F.n:=by exact_mod_cast hlt i hi0
    have hJ: (j:ℤ)<F.n:=by exact_mod_cast hlt j hj0
    have hh:=Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt];omega)
    exact hij (by omega)
  · intro i hi
    obtain ⟨i,hi0,rfl⟩:=Finset.mem_image.1 hi
    obtain ⟨hPair,hEnd⟩:=hPairs i (hlt i hi0)
    have hNorm:‖V i (s i)‖<1:=mem_ball1.1 (hEnd.lift _).1
    have hD:‖V i (s i)-F.η i‖≤A*(1/F.k+(1-‖V i (s i)‖)):=
      (hNear F c hc hCon G T hT hTau i (angleLog (α i)) (angleLog_re _) (by rw [exp_angleLog];exact hPair.nonzero)
        (θ i) (V i) hEnd.cont hEnd.lim hEnd.lift (s i)).1
    have hf:Real.log F.k+Λ≤dist UpperHalfPlane.I (toHp (V i (s i))):=by
      rw [dist_comm,←dd_zero_ycay,toHp_ycay _ hNorm]
      exact hFar i hi0
    apply end_near F.k_pos hA hΛ (η:=F.η i) (u:=toHp (V i (s i))) (x:=x) _ hf (by rw [dist_comm];exact hClose i hi0)
    rwa [toHp_ycay _ hNorm]

/-- The physical internal start of the pulled-back strand has cost
log k+O_d(1+τ), uniformly over every actual center Frame. -/
theorem actual_frame_dist_start {C:ℝ} (hC:1≤C):
    ∃ B:ℝ,1≤B∧∀(F:Frame C) (c:ℂ) (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple),
      ((F.S:Set ℂ)=centerMarks Deg.d c)→
      (∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))→
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀(i:ℤ) (α:ℝ) (τ:ℕ),|α|≤1/2→
      dd 0 ((T i).A (((Real.log 2/(Deg.d:ℝ)^τ:ℝ):ℂ)+angleLog α))≤Real.log F.k+B*(1+τ):=by
  letI:DynamicsDegree:=⟨Deg.d,Deg.hd⟩
  obtain ⟨M,hM,hMid⟩:=actual_frame_midpoint_distance (Deg:=Deg) hC
  have hdR:(2:ℝ)≤Deg.d:=by exact_mod_cast Deg.hd
  have hld:0≤Real.log (Deg.d:ℝ):=Real.log_nonneg (by linarith)
  let B:=1+M+π/Real.log 2+Real.log (Deg.d:ℝ)
  refine ⟨B,by dsimp [B];linarith [div_pos Real.pi_pos (Real.log_pos one_lt_two)],?_⟩
  intro F c G T hS hT hTau i α τ hα
  let A:ℂ→ℂ:=(T i).A
  have hAd:=actual_based_arm_hol G (idx_lt F.n_pos i).le (frame_cover F G T hS hT i) (hT i).A_cont (hT i).A_maps (hT i).A_eq
  have h1:=dd_arm_horizontal hAd (hT i).A_maps 0 α
  rw [show angleLog 0=0 by simp [angleLog],add_zero,zero_sub,abs_neg] at h1
  have h2:dd (A ((Real.log 2:ℂ)+angleLog α)) (A (((Real.log 2/(Deg.d:ℝ)^τ:ℝ):ℂ)+angleLog α))≤τ*Real.log (Deg.d:ℝ):=by
    refine (dd_arm_vertical hAd (hT i).A_maps α (Real.log_pos one_lt_two) (by positivity)).trans ?_
    rw [Real.log_div (Real.log_pos one_lt_two).ne' (by positivity),Real.log_pow,sub_sub_cancel,abs_of_nonneg (by positivity)]
  have h3:=hMid F c G T hT hTau i
  have hA₁:‖A (Real.log 2)‖<1:=(hT i).A_maps _ (by change 0≤((Real.log 2:ℝ):ℂ).re;rw [ofReal_re];exact Real.log_nonneg one_le_two)
  have hA₂:‖A ((Real.log 2:ℂ)+angleLog α)‖<1:=(hT i).A_maps _ (arm_start_H α _ (by positivity))
  have hA₃:‖A (((Real.log 2/(Deg.d:ℝ)^τ:ℝ):ℂ)+angleLog α)‖<1:=(hT i).A_maps _ (arm_start_H α _ (by positivity))
  have hT1:=dd_tri (a:=0) (b:=A (Real.log 2)) (c:=A ((Real.log 2:ℂ)+angleLog α)) (by simp) hA₁ hA₂
  have hT2:=dd_tri (a:=0) (b:=A ((Real.log 2:ℂ)+angleLog α)) (c:=A (((Real.log 2/(Deg.d:ℝ)^τ:ℝ):ℂ)+angleLog α)) (by simp) hA₂ hA₃
  have hh:=mul_le_mul_of_nonneg_left hα (show 0≤2*π/Real.log 2 by positivity)
  have hh':(2*π/Real.log 2)*(1/2)=π/Real.log 2:=by ring
  rw [hh'] at hh
  dsimp [B,A] at *
  nlinarith [Nat.cast_nonneg (α:=ℝ) τ,mul_nonneg (show 0≤1+M+π/Real.log 2 by positivity) (Nat.cast_nonneg (α:=ℝ) τ)]

end GeneralMultibrot.UnboundedActualEndpointOverlap
