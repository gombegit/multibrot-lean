/- True slow circle-product q-cycle, its exact integer labels, and
the whole consecutive fixed bin and positive cyclic permutation
persist through every real-radius normalized return, incl. t=0. -/
module
public import GeneralMultibrot.UnboundedSiblingOrderedSlowCycle
public import GeneralMultibrot.UnboundedSiblingCircleGap
public import GeneralMultibrot.UnboundedSiblingCircleIncidence
public import GeneralMultibrot.UnboundedSiblingBlaschkeIndex
public import GeneralMultibrot.UnboundedSiblingBlaschkeClusters
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedSiblingActualLabeledBin
open UnboundedSiblingBlaschkePolynomials UnboundedSiblingOrderedSlowCycle
open UnboundedSiblingCircleLift UnboundedSiblingCircleTracking
open UnboundedSiblingCircleIncidence UnboundedSiblingCircleGap
open ActualDynamicalRayOrder ActualCoLandingPeriod UnboundedComplexTransfer
set_option maxHeartbeats 3000000

theorem actual_slow_labeled_bin {k q:ℕ} (hk:0<k) (hq:2≤q):
    ∃ ε>0,∀ (P:Product k) (θ:ℝ) (t:Ico (0:ℝ) 1) {s δ C c ρ σ:ℝ},
      (∀ z∈closedBall (0:ℂ) 1,P.B z=phaseAngle θ*complexReturn (k+1) ((t:ℝ):ℂ) z)→
      0<s→s<1→0<δ→P.μ^q=(s:ℂ)→((k+1)^q:ℝ)/δ<2/(1-s)-1→
      (q:ℝ)*(k:ℝ)*Real.sqrt δ<ε/2→
      (∀ i<q,‖P.μ^i-phaseAngle ((i:ℝ)/q)‖<ε/2)→
      0<C→0<c→0<ρ→0<σ→
      ρ≤‖1-P.μ‖→(∀ j,‖P.a j-1‖≤C*σ)→
      (∀ j,c*σ^2≤1-‖P.a j‖^2 ∧ 1-‖P.a j‖^2≤C*σ^2)→
      (k:ℝ)*C*σ<ρ→δ<c/(2*C+1)^2→
      ∃ (a:ℂ) (K:ℕ→ℤ) (j:ℤ),
      ‖a‖=1 ∧ P.B^[q] a=a ∧ P.densityIter a q<1+δ ∧
      (∀ i<q,markLift (d:=k+1) (q:=q) (by omega) (by omega) θ t (K i)∈Ico (0:ℝ) 1) ∧
      (∀ i<q,phaseAngle (markLift (d:=k+1) (q:=q) (by omega) (by omega) θ t (K i))=P.B^[i] a) ∧
      ∀ u:Ico (0:ℝ) 1,
        (∀ i<q,markLift (d:=k+1) (q:=1) (by omega) one_pos θ u j <
          markLift (d:=k+1) (q:=q) (by omega) (by omega) θ u (K i) ∧
          markLift (d:=k+1) (q:=q) (by omega) (by omega) θ u (K i) <
          markLift (d:=k+1) (q:=1) (by omega) one_pos θ u (j+1)) ∧
        (∀ i l,i<l→l<q→markLift (d:=k+1) (q:=q) (by omega) (by omega) θ u (K i)<
          markLift (d:=k+1) (q:=q) (by omega) (by omega) θ u (K l)) ∧
        (∀ i<q,phaseAngle (liftReturn (k+1) θ u (markLift (d:=k+1) (q:=q) (by omega) (by omega) θ u (K i)))=
          phaseAngle (markLift (d:=k+1) (q:=q) (by omega) (by omega) θ u (K ((i+1)%q)))) := by
  obtain ⟨ε,hε,hOrder⟩:=actual_ordered_slow_cycle hk hq
  refine ⟨ε,hε,?_⟩
  intro P θ t s δ C c ρ σ hPB hs hs1 hδ hμ hIndex hSmall hMuC hC hc hρ hσ hMuS hA hA2 hσS hDel
  have hd:2≤k+1:=by omega
  have hq0:0<q:=by omega
  obtain ⟨b,hb,hFix,hSlow⟩:=P.slow_circle_point hk hq0 hs hs1 hμ hδ hIndex
  obtain ⟨a,x,⟨l,hl,haB⟩,haFix,ha,haSlow,hX,hMono⟩:=
    hOrder P hb hFix hδ.le hSlow.le hSmall hMuC
  have haStrict:P.densityIter a q<1+δ:=by rw [haB,Product.densityIter_periodic_iterate hk P hb hFix];exact hSlow
  let L:=liftReturn (k+1) θ t
  have hPhase(y:ℝ):phaseAngle (L y)=P.B (phaseAngle y):=by
    rw [show L=liftReturn (k+1) θ t from rfl,liftReturn_phase θ t.2.1 t.2.2 (by omega),
      hPB _ (mem_closedBall_zero_iff.2 (norm_phaseAngle y).le)]
  have hIter(n:ℕ)(y:ℝ):phaseAngle (L^[n] y)=P.B^[n] (phaseAngle y):=by
    induction n with
    | zero=>rfl
    | succ n ih=>rw [iterate_succ_apply',hPhase,iterate_succ_apply',ih]
  classical
  have hLabels(i:ℕ)(hi:i<q):∃ m:ℤ,displacement (k+1) q θ t (x i)=m:=by
    have hP:phaseAngle (L^[q] (x i))=phaseAngle (x i):=by
      rw [hIter,(hX i hi).2,←iterate_add_apply,Nat.add_comm,iterate_add_apply,haFix]
    obtain ⟨m,hm⟩:=phaseAngle_eq_iff.1 hP
    exact ⟨m,by change L^[q] (x i)-x i=m;linarith⟩
  let K:ℕ→ℤ:=fun i=>if hi:i<q then Classical.choose (hLabels i hi) else 0
  have hK(i:ℕ)(hi:i<q):x i=markLift hd hq0 θ t (K i):=by
    apply markLift_unique
    dsimp [K]
    rw [dif_pos hi]
    exact Classical.choose_spec (hLabels i hi)
  obtain ⟨hFixed,hOut⟩:=P.slow_cycle_cluster_separation hk hσ hC hc hρ hMuS hA hA2 hσS hDel ha haSlow
  let X:Set ℝ:=x '' (Iio q)
  have hXN:X.Nonempty:=⟨x 0,⟨0,show 0∈Iio q from hq0,rfl⟩⟩
  have hXR:X⊆Icc 0 1:=by rintro _ ⟨i,hi,rfl⟩;exact Ico_subset_Icc_self (hX i hi).1
  have hXO:∀ y∈X,(C+1)*σ<‖phaseAngle y-1‖:=by
    rintro y ⟨i,hi,rfl⟩;rw [(hX i hi).2];exact hOut i hi
  have hF(j:ℤ):‖phaseAngle (markLift hd (q:=1) one_pos θ t j)-1‖≤(C+1)*σ:=by
    apply hFixed _ (norm_phaseAngle _)
    rw [←hPhase]
    change phaseAngle (liftReturn (k+1) θ t (markLift hd (q:=1) one_pos θ t j))=_
    rw [markLift_forward]
    have he:((k+1:ℕ):ℤ)*j=j+(((k+1:ℕ):ℤ)^1-1)*j:=by ring
    rw [he,markLift_period,phaseAngle_add_int]
  obtain ⟨j,hGap⟩:=all_selected_in_fixed_gap hd θ t (by positivity : 0≤(C+1)*σ) X hXN hXR hXO hF
  have hG(i:ℕ)(hi:i<q):markLift hd (q:=1) one_pos θ t j < markLift hd hq0 θ t (K i) ∧
      markLift hd hq0 θ t (K i)<markLift hd (q:=1) one_pos θ t (j+1):=by
    rw [←hK i hi]
    exact hGap _ ⟨i,hi,rfl⟩
  have hForward(i:ℕ)(hi:i<q):
      phaseAngle (liftReturn (k+1) θ t (markLift hd hq0 θ t (K i)))=
        phaseAngle (markLift hd hq0 θ t (K ((i+1)%q))):=by
    rw [←hK _ hi,←hK _ (Nat.mod_lt _ hq0),hPhase,(hX i hi).2,(hX _ (Nat.mod_lt _ hq0)).2]
    have hP:IsPeriodicPt P.B q a:=haFix
    rw [hP.iterate_mod_apply,iterate_succ_apply']
  refine ⟨a,K,j,ha,haFix,haStrict,?_,?_,?_⟩
  · intro i hi;rw [←hK i hi];exact (hX i hi).1
  · intro i hi;rw [←hK i hi];exact (hX i hi).2
  · intro u
    refine ⟨fun i hi=>fixed_bin_preserved hd hq0 θ t u j (K i) (hG i hi).1 (hG i hi).2,?_,?_⟩
    · intro i l hil hl
      have hi:=hil.trans hl
      have he:K i<K l:= (markLift_strictMono hd hq0 θ t).lt_iff_lt.1 (by rw [←hK _ hi,←hK _ hl];exact hMono i l hil hl)
      exact markLift_strictMono hd hq0 θ u he
    · intro i hi
      exact forward_phase_preserved hd hq0 θ t u (K i) (K ((i+1)%q)) (hForward i hi)

end GeneralMultibrot.UnboundedSiblingActualLabeledBin
