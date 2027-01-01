/-
Every phase of a genuine little return, with a genuine physical
fixed-return landing mark, is punctured preconnected. The positive
phase tail is a homeomorphism because it avoids the sole critical
step. The model fixed-ray noncut is obtained by actual straightening
and invariant exterior access, never presumed in the parent star.
-/
module
public import GeneralMultibrot.ActualLittlePhaseHomeomorph
public import GeneralMultibrot.ActualHybridPeriodicAccess
public import GeneralMultibrot.ActualLittleFillProperties
public import GeneralMultibrot.ActualBetaNoncut
public import GeneralMultibrot.ActualLandingPhasePeriod
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualHybridPeriodicAccess GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualBetaNoncut GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.ActualValuePhaseRawCore GeneralMultibrot.ActualLandingPhasePeriod
noncomputable section
namespace GeneralMultibrot.ActualArbitraryChildPhaseNoncut
set_option maxHeartbeats 2400000

/-- Genuine noncritical tail of any positive intermediate old phase. -/
theorem actual_positive_little_phase_homeomorph {d n i:ℕ} (hd:2≤d) (hn:0<n)
    (hi : 0 < i) (hiN:i<n) {c:ℂ} (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip : ∀ z ∈ L.U, ∀ k : ℕ, 0 < k → k < n → (criticalIter d c)^[k] z ≠ 0)
    (h0:(0:ℂ)∈littleFill L) :
    ∃ e:↥((criticalIter d c)^[i] '' littleFill L) ≃ₜ littleFill L,
      ∀ z:↥((criticalIter d c)^[i] '' littleFill L),(e z:ℂ)=(criticalIter d c)^[n-i] (z:ℂ) := by
  let f:=criticalIter d c
  let F:=f^[n]
  let G:=f^[n-i]
  let K:=littleFill L
  let C:=f^[i] '' K
  let W:=f^[i] '' L.U
  have h0V:F 0∈L.V := L.maps (littleFill_subset_U L h0)
  have hW:W=connectedComponentIn (G ⁻¹' L.V) (f^[i] 0) := by
    change (criticalIter d c)^[i] '' L.U=connectedComponentIn (((criticalIter d c)^[n-i]) ⁻¹' L.V) ((criticalIter d c)^[i] 0)
    rw [hU]
    exact phase_image_component hd c hiN.le L.Vopen hVb h0V
  have hBase:G (f^[i] 0)∈L.V := by
    dsimp [G]
    rw [←iterate_add_apply,Nat.sub_add_cancel hiN.le]
    exact h0V
  have hAvoid:∀z∈connectedComponentIn (G ⁻¹' L.V) (f^[i] 0),∀ k<n-i,f^[k] z≠0 := by
    intro z hz k hk
    rw [←hW] at hz
    obtain ⟨w,hw,rfl⟩:=hz
    rw [←iterate_add_apply]
    exact hSkip w hw (k+i) (by omega) (by omega)
  have hInject:InjOn G W := by
    rw [hW]
    exact actual_full_noncritical_iterate_inj hd c L.Vopen hVb hVf hBase hAvoid
  have hCW:C⊆W := image_mono (littleFill_subset_U L)
  have hImage:G '' C=K := by
    rw [show G '' C=F '' K from by
      dsimp [G,C,F];rw [image_image];congr 1
      funext z;rw [←iterate_add_apply,Nat.sub_add_cancel hiN.le]]
    exact actual_return_image_little_fill hd L hU hVc hVb h0
  have hMap:MapsTo G C K := fun z hz=>hImage ▸ mem_image_of_mem G hz
  let g:C→K := fun z=>⟨G z,hMap z.2⟩
  have hCont:Continuous g := ((return_continuous d c (n-i)).comp continuous_subtype_val).subtype_mk _
  have hInj:Injective g := fun x y he=>Subtype.ext (hInject (hCW x.2) (hCW y.2) (congrArg Subtype.val he))
  have hSurj:Surjective g := by
    intro y
    obtain ⟨x,hx,he⟩ : (y:ℂ)∈G '' C := hImage.symm ▸ y.2
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  have hComp:IsCompact C := (littleFill_isCompact L).image (return_continuous d c i)
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hComp
  let e: C ≃ₜ K := (Equiv.ofBijective g ⟨hInj,hSurj⟩).toHomeomorphOfContinuousClosed hCont hCont.isClosedMap
  exact ⟨e,fun _=>rfl⟩

/-- Genuine uniform phase homeomorphism, including the critical-zero
phase where the correct tail is the identity (not the degree-d return). -/
theorem actual_arbitrary_little_phase_homeomorph {d n i:ℕ} (hd:2≤d) (hn:0<n)
    (hiN:i<n) {c:ℂ} (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip : ∀ z ∈ L.U, ∀ k : ℕ, 0 < k → k < n → (criticalIter d c)^[k] z ≠ 0)
    (h0:(0:ℂ)∈littleFill L) :
    ∃ j:ℕ,∃ e:↥((criticalIter d c)^[i] '' littleFill L) ≃ₜ littleFill L,
      ∀ z:↥((criticalIter d c)^[i] '' littleFill L),(e z:ℂ)=(criticalIter d c)^[j] (z:ℂ) := by
  by_cases hi:i=0
  · subst i
    have he:(criticalIter d c)^[0] '' littleFill L=littleFill L := by simp
    refine ⟨0,Homeomorph.setCongr he,?_⟩
    intro z
    rfl
  · obtain ⟨e,he⟩:=actual_positive_little_phase_homeomorph hd hn (Nat.pos_of_ne_zero hi) hiN L hU hVc hVb hVf hSkip h0
    exact ⟨n-i,e,he⟩

/-- An arbitrary true child phase with a fixed-return physical access
is a nontrivial connected compact set punctured preconnected at its
actual landing mark. In particular the hypothesis of the genuine
satellite child sector assignment follows for that child phase. -/
theorem actual_arbitrary_little_phase_noncut {d n i:ℕ} (hd:2≤d) (hn:0<n)
    (hiN:i<n) {c b:ℂ} (hc:c∈multibrotSet d) (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip : ∀ z ∈ L.U, ∀ k : ℕ, 0 < k → k < n → (criticalIter d c)^[k] z ≠ 0)
    (h0:(0:ℂ)∈littleFill L) (hb:b∈(criticalIter d c)^[i] '' littleFill L)
    {A:ℝ} (hA:A∈landingAngles d hd c b) (hAP:(phaseAngle A)^(d^n)=phaseAngle A) :
    let C:=(criticalIter d c)^[i] '' littleFill L
    IsCompact C ∧ IsPreconnected C ∧ (C\{b}).Nonempty ∧ IsPreconnected (C\{b}) := by
  let C:=(criticalIter d c)^[i] '' littleFill L
  obtain ⟨j,e,he⟩:=actual_arbitrary_little_phase_homeomorph hd hn hiN L hU hVc hVb hVf hSkip h0
  obtain ⟨a,χ,J,ha,hχ0,hJc,hJi,hχ,hTransfer⟩:=actual_hybrid_periodic_ray_transfers hd hn hc L hU hVc hVb hVf hSkip h0
  let z:=e ⟨b,hb⟩
  let u:=(phaseAngle A)^(d^j)
  have hu:‖u‖=1 := by simp [u,norm_phaseAngle]
  have hUFix:u^(d^(n*1))=u := by
    dsimp [u];rw [mul_one,←pow_mul,Nat.mul_comm (d^j) (d^n),pow_mul,hAP]
  have hRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 (z:ℂ)) := by
    have h:=image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle A) j hA
    rw [show (z:ℂ)=(criticalIter d c)^[j] b from he ⟨b,hb⟩]
    exact h
  obtain ⟨v,hv,hVFix,hCirc,hLand⟩:=hTransfer 1 one_pos z u hu hUFix hRay
  obtain ⟨θ,hθ⟩:=exists_real_angle hv
  have hθL:θ∈landingAngles d hd a (χ z:ℂ) := by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle θ)) (𝓝[>] 0) (𝓝 (χ z:ℂ))
    rw [hθ];exact hLand
  have hθF:(phaseAngle θ)^d=phaseAngle θ := by rw [hθ];simpa only [pow_one] using hVFix
  have hNC:(IsPreconnected (C\{b})) :=
    marked_noncut_transfer_homeomorph (e.trans χ) ⟨b,hb⟩ (actual_beta_noncut hd ha hθL hθF).isPreconnected
  have hComp:IsCompact C := (littleFill_isCompact L).image (return_continuous d c i)
  have hConn:IsPreconnected C :=
    (actual_littleFill_connected hd hn L hU hVb hVf hSkip h0).isPreconnected.image _ (return_continuous d c i).continuousOn
  obtain ⟨x,hx,y,hy,hxy⟩:=actual_little_fill_nontrivial hd hn L h0
  let X:=e.symm ⟨x,hx⟩
  let Y:=e.symm ⟨y,hy⟩
  have hXY:(X:ℂ)≠(Y:ℂ) := by
    intro he'
    have hEq:X=Y:=Subtype.ext he'
    have heq:=e.symm.injective hEq
    exact hxy (congrArg Subtype.val heq)
  have hNE:(C\{b}).Nonempty := by
    by_cases hh:(X:ℂ)=b
    · exact ⟨Y,Y.2,(fun hyb=>hXY (hh.trans hyb.symm))⟩
    · exact ⟨X,X.2,hh⟩
  exact ⟨hComp,hConn,hNE,hNC⟩

end GeneralMultibrot.ActualArbitraryChildPhaseNoncut
