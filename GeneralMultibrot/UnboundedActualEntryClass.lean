/- Actual uniform entry geometry on physical bounded-record satellite chains.
All exterior portrait rays, rather than only the two cap rays, are bounded by
using exact contact transitivity and the true based inverse branch. -/
module
public import GeneralMultibrot.UnboundedSibling19MetricNF
public import GeneralMultibrot.UnboundedActualEntryContactOrbit
public import GeneralMultibrot.UnboundedActualEntryRayShift
public import GeneralMultibrot.UnboundedActualFrameCharacteristicCap
public import GeneralMultibrot.UnboundedActualProp113
public import GeneralMultibrot.UnboundedActualFrameInjectivity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling19
open UnboundedCuspTheory UnboundedNearRoot
open UnboundedNearRoot.Cyc (Sat Disks InjDisks RayDisks)
open UnboundedActualCenterFrame UnboundedActualCenterWind UnboundedActualCenterCuspFamily
open UnboundedCenterIntegerIndex UnboundedActualCenterNetLift UnboundedActualRayPairEnd
open UnboundedDiskMetric CenterPhaseDynamics CenterContactDynamics CenterContactUniqueness
open ActualDynamicalRayOrder ActualRayReturnOrder ActualMovingDepthFamily UnboundedActualDelayChain
open UnboundedNonfixedPairs UnboundedNonfixedLemma111 UnboundedNonfixedChainSideSeed
open ActualMotionQuasisymmetry ParameterRaysCore ActualDynamicalBoettcher
open UnboundedActualEntryContactOrbit UnboundedActualEntryRayShift ActualBasedOneRay ActualBasedRayTransfer
open UnboundedActualFrameCharacteristicCap UnboundedActualProp113 UnboundedActualFrameInjectivity
open UnboundedActualNormalizedCusp UnboundedActualCapSideSeed
open SatelliteChains (UU)
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false

/-- The additional genuine portrait data for a physical class. -/
def PhysicalRayClass {𝓒:Set (Sat C Λ)}(D:∀Z∈𝓒,Disks Z)(Q₀:ℕ):Prop:=
  PhysicalChainMetricClass D Q₀ ∧ ∀ Z hZ (i:ℤ),
    let c:=(D Z hZ).W 1 0
    ∃ θ:ℝ, θ∈landingAngles Deg.d Deg.hd c ((D Z hZ).B i 0) ∧
      (phaseAngle θ)^(Deg.d^Z.Z.n)=phaseAngle θ ∧
      (∀ t:ℝ,Z.R.diskPt i t 0=dynamicalDepthPoint Deg.d Deg.hd c θ t) ∧
      ∃ j:ℕ,j<Z.Z.n ∧ (D Z hZ).B i 0∈phaseContacts Deg.d c Z.Z.n j

/-- Center orbit range is exactly the actual set omitted by the based disks. -/
lemma physical_class_marks {Z:Sat C Λ}(D:Disks Z) {C':ℝ} (F:Frame C') {c:ℂ}
    (hc:IsCenter Deg.d c F.n)(hW:∀i:ℤ,D.W i 0=orbitPoint Deg.d c 0 (idx F.n i)):
    (range fun i:ℤ=>D.W i 0)=centerMarks Deg.d c:=by
  ext z;constructor
  · rintro ⟨i,rfl⟩;exact ⟨idx F.n i,(hW i).symm⟩
  · rintro ⟨m,rfl⟩
    refine ⟨(m:ℤ),?_⟩
    change D.W (m:ℤ) 0=orbitPoint Deg.d c 0 m
    rw [hW]
    have hi:idx F.n (m:ℤ)=m%F.n:=by exact_mod_cast (idx_cast F.n_pos (m:ℤ))
    rw [hi]
    exact (ActualShortestPortraitSector.orbitPoint_mod_period hc.periodic m).symm

/-- True full-size physical frames reconstructed at every member of the
class, retaining exact n,k and the orbit puncture set. -/
theorem actual_ray_disks_from_chain_NF (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c):
    ∃ Q₀:ℕ,∀{𝓒:Set (Sat C Λ)}{D:∀Z∈𝓒,Disks Z},PhysicalRayClass D Q₀→
      InjDisks 𝓒 D ∧ RayDisks 𝓒 D :=by
  obtain ⟨C₁,D₀,L₀,hC₁,hD₀,hL₀,hExist,hInit⟩:=actual_nonfixed_prop_10_7 E hE
  obtain ⟨L₁,X,hL₁,hX,hSeed⟩:=actual_nonfixed_chain_side_seed (Deg:=Deg) hC₁ (by linarith:0<D₀) E hE
  obtain ⟨C₁₇,hC17,h113⟩:=actual_prop113 (Deg:=Deg) hC₁ hX.le
  obtain ⟨A,k₀,hA,hInj⟩:=actual_uniform_frame_based_injectivity (Deg:=Deg) hC₁
  let Q₀:=max 2 ⌈Real.exp (max L₀ L₁)⌉₊
  refine ⟨Q₀,?_⟩
  intro 𝓒 D hClass
  have hAll : ∀ Z hZ,∃ Q:ℕ,∃ P:ActualNFProfile C₁ Q Z.Z.n ((D Z hZ).W 1 0),
      2≤Q ∧ Z.U=UU Q ∧ P.F.k=Z.Z.k ∧
      Chain Deg.d Q Z.Z.n ((D Z hZ).W 1 0) ∧
      (range fun i:ℤ=>(D Z hZ).W i 0)=centerMarks Deg.d ((D Z hZ).W 1 0) ∧
      L₀≤Real.log (10*(Q:ℝ)) ∧ L₁≤Real.log (10*(Q:ℝ)):=by
    intro Z hZ
    let D':=D Z hZ
    let c:=D'.W 1 0
    obtain ⟨Q,hQ₀,hQ,hU,hChain,hW,p,b,hnp,hb,hPer⟩:=hClass.1 Z hZ
    have hn2:2≤Z.Z.n:=Z.Z.two_le.trans (ActualSiblingFam.k_le_n Z.Z)
    obtain ⟨P⟩:=hExist (by omega:1<Z.Z.n) hChain
    have hn:P.F.n=Z.Z.n:=P.n_eq
    have hPer':ExactPeriodicPoint Deg.d c b p:=hPer
    have hb':b∈phaseContacts Deg.d c P.F.n 1:=by rwa [hn]
    have hidx:=idx_one (hn.symm ▸ hn2)
    have hPC:P.F.P 1 0∈phaseContacts Deg.d c P.F.n 1:=by rw [←hidx];exact P.hContact 1
    have hEq:P.F.P 1 0=b:=actual_center_phase_contacts_subsingleton Deg.hd P.hc 1 hPC hb'
    have hp':P.F.nm=p:=(P.hPer 1).2.symm.trans (hEq.symm ▸ hPer').2
    have hk:P.F.k=Z.Z.k:=by
      have h1:P.F.n=P.F.k*P.F.nm:=rfl
      have hEqN:Z.Z.k*p=P.F.k*p:=hnp.symm.trans (hn.symm.trans (h1.trans (congrArg (fun x=>P.F.k*x) hp')))
      exact (Nat.eq_of_mul_eq_mul_right hPer.1 hEqN).symm
    have hQmax:(Real.exp (max L₀ L₁):ℝ)≤Q:=(Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (max L₀ L₁)⌉₊≤Q from (le_max_right _ _).trans hQ₀))
    have hL:max L₀ L₁≤Real.log (10*(Q:ℝ)):=by
      have h:(0:ℝ)<Q:=by exact_mod_cast (show 0<Q by omega)
      have h0:0<(10*(Q:ℝ)):=mul_pos (by norm_num) h
      rw [←Real.exp_le_exp,Real.exp_log h0]
      linarith
    have hW':∀ i:ℤ,D'.W i 0=orbitPoint Deg.d c 0 (idx P.F.n i):=by
      intro i;rw [hn];exact hW i
    exact ⟨Q,P,hQ,hU,hk,hChain,physical_class_marks D' P.F P.hc hW', (le_max_left _ _).trans hL,(le_max_right _ _).trans hL⟩
  constructor
  · refine ⟨A,by linarith,k₀,?_⟩
    intro Z hZ hk i
    let D':=D Z hZ
    let c:=D'.W 1 0
    obtain ⟨Q,P,hQ,hU,hk',hChain,hMarks,hL0,hL⟩:=hAll Z hZ
    obtain ⟨θ,hθ,hθper,hDepth,j,hj,hjB⟩:=hClass.2 Z hZ i
    have hj':j<P.F.n:=by rwa [P.n_eq]
    have hPC:P.F.P (j:ℤ) 0∈phaseContacts Deg.d c P.F.n j:=by
      have hi:idx P.F.n (j:ℤ)=j:=by
        have hi':idx P.F.n (j:ℤ)=j%P.F.n:=by exact_mod_cast (idx_cast P.F.n_pos (j:ℤ))
        rw [hi',Nat.mod_eq_of_lt hj']
      have hh:=P.hContact (j:ℤ)
      rw [hi] at hh;exact hh
    have hb:P.F.P (j:ℤ) 0=D'.B i 0:=actual_center_phase_contacts_subsingleton Deg.hd P.hc j hPC (P.n_eq.symm ▸ hjB)
    have hP:Univ (centerMarks Deg.d c)ᶜ (P.F.P (j:ℤ)):=by rw [←P.hS];exact P.F.P_univ _
    have hD:Univ (centerMarks Deg.d c)ᶜ (D'.cov i):=by rw [←hMarks];exact (D'.based i).1
    obtain ⟨η,hη,hRot⟩:=based_universal_covers_rotation hP hD (hb.trans (D'.based i).2.symm)
    have hJ:InjOn (P.F.P (j:ℤ)) {u|‖u‖≤1-A/P.F.k}:=(hInj P.F (by rwa [hk']) c P.hc P.hS P.hPer P.G P.T P.hT P.hTau A le_rfl).1 _
    intro u hu v hv huv
    have hpos:0≤A:=by linarith
    have hu1:‖u‖<1:=lt_of_lt_of_le (mem_ball_zero_iff.1 hu) (sub_le_self _ (div_nonneg hpos (by positivity)))
    have hv1:‖v‖<1:=lt_of_lt_of_le (mem_ball_zero_iff.1 hv) (sub_le_self _ (div_nonneg hpos (by positivity)))
    have hEq:η*u=η*v:=hJ (by change ‖η*u‖≤_;rw [norm_mul,hη,one_mul,hk'];exact (mem_ball_zero_iff.1 hu).le)
      (by change ‖η*v‖≤_;rw [norm_mul,hη,one_mul,hk'];exact (mem_ball_zero_iff.1 hv).le)
      (by rw [hRot _ (mem_ball_zero_iff.2 hu1),hRot _ (mem_ball_zero_iff.2 hv1)];exact huv)
    exact mul_left_cancel₀ (by intro h;rw [h,norm_zero] at hη;norm_num at hη) hEq
  · intro a ha
    let K:=65+32*C₁₇+C₁₇*a
    let N:=⌈2*a+1⌉₊
    refine ⟨K,N,?_⟩
    intro Z hZ hN i s hs
    let D':=D Z hZ
    let c:=D'.W 1 0
    obtain ⟨Q,P,hQ,hU,hk,hChain,hMarks,hL0,hL⟩:=hAll Z hZ
    obtain ⟨θ,hθ,hθPer,hDepth,j,hj,hjB⟩:=hClass.2 Z hZ i
    let L:=Real.log (10*(Q:ℝ))
    have hLone:1≤L:=hL₁.trans hL
    have hn2:2≤P.F.n:=by rw [P.n_eq];exact Z.Z.two_le.trans (ActualSiblingFam.k_le_n Z.Z)
    have hidx:=idx_one hn2
    have hC0:(phaseContacts Deg.d c P.F.n 0).Nonempty:=⟨P.F.P 0 0,by simpa [idx] using P.hContact 0⟩
    have hPC:P.F.P 1 0∈phaseContacts Deg.d c P.F.n 1:=by rw [←hidx];exact P.hContact 1
    have hG:P.F.P 1 0=P.G.H 1 1:=by
      have h:=(P.hT 1).A_eq 0 wire_zero
      rw [(P.hT 1).A_zero,neg_zero,Complex.exp_zero,hidx] at h
      exact h
    obtain ⟨α,β,hab,hb1,hα,hβ,hαPer,hβPer,hNo,hSector,_⟩:=actual_frame_characteristic_cap Deg.hd hn2 P.hc hC0 P.G (hG ▸ hPC)
    have hαL:α∈landingAngles Deg.d Deg.hd c (P.G.H 1 1):=by
      simpa only [landingAngles,mem_ofPred_eq,ActualOrbitPortraitUnlink.physicalStrip_eq_angle_ray] using hα
    have hβL:β∈landingAngles Deg.d Deg.hd c (P.G.H 1 1):=by
      simpa only [landingAngles,mem_ofPred_eq,ActualOrbitPortraitUnlink.physicalStrip_eq_angle_ray] using hβ
    have hCh:Chain Deg.d Q P.F.n c:=by rwa [P.n_eq]
    have hSide:=hSeed P.F c P.hc P.G P.T P.hS P.hT P.hw P.hF P.hContact P.hPer P.hTau Q hQ hCh hL
      (hInit Q hQ hL0 hChain P) 1 hidx α β hab hb1 (by rwa [hidx]) (by rwa [hidx]) (by simpa [hidx] using hNo) (by simpa [hidx] using hSector)
    have hP:Univ (centerMarks Deg.d c)ᶜ (P.F.P 1):=by rw [←P.hS];exact P.F.P_univ _
    have hD:Univ (centerMarks Deg.d c)ᶜ (D'.cov i):=by rw [←hMarks];exact (D'.based i).1
    have hαL':α∈landingAngles Deg.d Deg.hd c (P.G.H (idx P.F.n 1) (phaseAngle 0)):=by simpa [hidx,phaseAngle] using hαL
    obtain ⟨V,hV⟩:=actual_pair_end Deg.hd P.hc P.G hP (P.hT 1).A_maps (P.hT 1).A_eq hαL'
    have hV0:Tendsto V atTop (𝓝 0):=by simpa [angleLog,(P.hT 1).A_zero] using hV.lim
    have hαC:α∈landingAngles Deg.d Deg.hd c (P.F.P 1 0):=hG.symm ▸ hαL
    obtain ⟨m,hm,hBase,hAngle⟩:=actual_chain_contact_ray_shift Deg.hd E hE hCh hn2 hC0 hPC (by rwa [P.n_eq]) (P.n_eq.symm ▸ hjB) hαC hθ hαPer (by rwa [P.n_eq])
    obtain ⟨R,hR,hRm,hR0,hRe⟩:=actual_based_inverse_shift Deg.hd c m hD hP (by rw [(D'.based i).2];exact hBase)
    have hcenterLand:Tendsto (dynamicalDepthPoint Deg.d Deg.hd c θ) atTop (𝓝 (D'.cov i 0)):=by rw [(D'.based i).2];exact depth_lands Deg.hd hθ
    obtain ⟨J,hJc,hJ0,hJ⟩:=actual_one_ray_lift Deg.hd P.hc hD θ hcenterLand
    have hShift:=actual_two_ray_based_shift Deg.hd P.hc hD hP hR hRm hR0 hRe θ α hAngle hJc hJ0 hV.cont hV0 hV.lift hJ
    have hNk:(2*a+1:ℝ)≤P.F.k:=(Nat.le_ceil _).trans (by exact_mod_cast (show N≤P.F.k by rwa [hk]))
    have haK:a<(P.F.k:ℝ)/2:=by linarith
    have hUU:L^2≤32*UU Q:=log10_sq_le_UU hQ
    have hSQ:Real.sqrt L≤L^2:=by
      have h1:=Real.sq_sqrt (by linarith:0≤L)
      have h2:1≤Real.sqrt L:=by rw [Real.le_sqrt (by norm_num) (by linarith)];linarith
      have h3:Real.sqrt L≤L:=by nlinarith [mul_nonneg (sub_nonneg.mpr h2) (Real.sqrt_nonneg L)]
      linarith [show L≤L^2 by nlinarith [mul_nonneg (sub_nonneg.mpr hLone) (show 0≤L by linarith)]]
    have hU1:1≤UU Q:=by unfold UU; nlinarith [sq_nonneg (Real.log (2*(Q:ℝ)))]
    have hBig:2*L^2+C₁₇*Real.sqrt L+C₁₇*a+1≤K*UU Q:=by
      have h1:2*L^2≤64*UU Q:=by linarith
      have h2:C₁₇*Real.sqrt L≤32*C₁₇*UU Q:=by nlinarith [mul_le_mul_of_nonneg_left (hSQ.trans hUU) (by linarith:0≤C₁₇)]
      have h3:C₁₇*a+1≤(C₁₇*a+1)*UU Q:=le_mul_of_one_le_right (by positivity) hU1
      dsimp [K];nlinarith
    have hmR:(m:ℝ)<P.F.n:=by exact_mod_cast hm
    have hs':(P.F.n:ℝ)*K*UU Q≤s:=by simpa [P.n_eq,hU] using hs
    have hBound:(P.F.n:ℝ)*(2*L^2+C₁₇*Real.sqrt L+C₁₇*a)≤s-m:=by
      have hh:=mul_le_mul_of_nonneg_left hBig (show 0≤(P.F.n:ℝ) by positivity)
      nlinarith
    have hNorm:‖V (s-m)‖<1-a/P.F.k:=(h113 P.F c P.hc P.G P.T P.hS P.hT P.hTau 1 L α β hLone hSide α (Or.inl rfl) (by rwa [hidx]) hαPer V hV (s-m)).2.1 a ha haK hBound
    have hJnorm:‖J s‖<1-a/Z.Z.k:=by
      have he:J s=R (V (s-m)):=by convert hShift (s-m) using 1 <;> ring
      rw [he,←hk]
      exact lt_of_le_of_lt (norm_le_norm_of_mapsTo_ball hR (fun z hz=>mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 (hRm hz)).le) hR0 (mem_ball_zero_iff.1 (hV.lift _).1)) hNorm
    exact ⟨J s,mem_ball_zero_iff.2 hJnorm,(hDepth s).trans (hJ s).2.symm⟩

end GeneralMultibrot.ActualSibling19
