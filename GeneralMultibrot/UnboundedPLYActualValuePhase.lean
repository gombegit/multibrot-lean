/- Actual critical-value little return, not a model in a hypothetical quadratic phase.
The real (n−1)-tail is univalent on physical f(U); conjugating the
critical-zero return through this tail gives the genuine degree-d
polynomial-like return at f(K). -/
module
public import GeneralMultibrot.UnboundedPLYExterior
public import GeneralMultibrot.ActualLittlePhaseHomeomorph
public import GeneralMultibrot.ActualLittleFillProperties
public import GeneralMultibrot.ActualReturnAnalyticCollars

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.LittleCycleFullness
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.UnboundedPLYExterior
namespace GeneralMultibrot.UnboundedPLYActualValuePhase
set_option maxHeartbeats 2000000

/-- Actual critical-value return, with degree exactly d and the filled-set
identity on the complete physical domains. -/
theorem actual_critical_value_dyn {d n:ℕ} (hd:2≤d) (hn:0<n) {c:ℂ}
    (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n])⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀ z∈L.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L) :
    ∃ D D':Set ℂ,D=criticalIter d c '' L.U ∧
      Dyn d ((criticalIter d c)^[n]) (criticalIter d c '' littleFill L) D D' := by
  let f:=criticalIter d c
  let F:=f^[n]
  let G:=f^[n-1]
  let K₀:=littleFill L
  let K₁:=f '' K₀
  let D:=f '' L.U
  have h0U : (0:ℂ)∈L.U := littleFill_subset_U L h0
  have h0V : F 0∈L.V := L.maps h0U
  have hDphase : D=connectedComponentIn (G⁻¹' L.V) (f 0) := by
    dsimp [D,G]
    rw [hU]
    simpa only [iterate_one] using phase_image_component (n:=n) (i:=1) hd c (by omega) L.Vopen hVb h0V
  have hFo : IsOpenMap F := iterate_isOpenMap hd c n
  have hdo : Differentiable ℂ F := LittleCycleDynamics.iterate_holo d c n
  have hGd : Differentiable ℂ G := LittleCycleDynamics.iterate_holo d c (n-1)
  have hFf : ∀ z:ℂ,F z=G (f z) := by intro z;dsimp [F,G];rw [←iterate_succ_apply,show (n-1).succ=n by omega]
  have hFf' : ∀ z:ℂ,F z=f (G z) := by intro z;dsimp [F,G];rw [show n=(n-1).succ by omega];exact iterate_succ_apply' f (n-1) z
  have hGD : G (f 0)∈L.V := hFf 0 ▸ h0V
  have hDo : IsOpen D := criticalIter_isOpenMap hd c _ L.Uopen
  have hDc : IsPreconnected D := by rw [hDphase]; exact isPreconnected_connectedComponentIn
  have hAvoid : ∀ z∈connectedComponentIn (G⁻¹' L.V) (f 0),∀ i < n-1, f^[i] z≠0 := by
    intro z hz i hi
    rw [←hDphase] at hz
    obtain ⟨w,hw,rfl⟩:=hz
    rw [←iterate_succ_apply]
    exact hSkip w hw (i+1) (by omega) (by omega)
  have hGinj : InjOn G D := by
    rw [hDphase]
    exact actual_full_noncritical_iterate_inj hd c L.Vopen hVb hVf hGD hAvoid
  have hGim : G '' D=L.V := by
    rw [hDphase]
    have he := phase_image_component (n:=n-1) (i:=n-1) hd c le_rfl L.Vopen hVb hGD
    rw [Nat.sub_self,iterate_zero,preimage_id] at he
    have h1 : connectedComponentIn L.V (G (f 0))=L.V:=
      subset_antisymm (connectedComponentIn_subset _ _) (hVc.subset_connectedComponentIn hGD subset_rfl)
    rw [h1] at he
    exact he
  have hGbij : BijOn G D L.V := ⟨fun z hz=>hGim ▸ mem_image_of_mem _ hz,hGinj,fun z hz=>hGim.symm ▸ hz⟩
  let I:=invFunOn G D
  have hIinv : InvOn I G D L.V := hGbij.invOn_invFunOn
  have hIb : BijOn I L.V D := hGbij.symm hIinv.symm
  have hId : DifferentiableOn ℂ I L.V := by
    have h := DifferentiableOn.invFunOn hGd.differentiableOn hDo hGinj
    rwa [hGim] at h
  let D' := I '' L.U
  have hUsub : L.U⊆L.V := subset_closure.trans L.closureIn
  have hD'o : IsOpen D' := TauCeti.isOpen_image_of_differentiableOn_of_injOn L.Uopen
    (hId.mono hUsub) (hIb.injOn.mono hUsub)
  have hIc : IsCompact (I '' closure L.U) := L.compactClosure.image_of_continuousOn (hId.continuousOn.mono L.closureIn)
  have hD'cl : closure D'⊆I '' closure L.U := closure_minimal (image_mono subset_closure) hIc.isClosed
  have hD'clD : closure D'⊆D := hD'cl.trans (by
    rintro z ⟨w,hw,rfl⟩;exact hIb.mapsTo (L.closureIn hw))
  have hD'c : IsCompact (closure D') := hIc.of_isClosed_subset isClosed_closure hD'cl
  have hD'eq (z:ℂ) : z∈D' ↔ z∈D ∧ G z∈L.U := by
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨hIb.mapsTo (hUsub hw),by rw [hIinv.2 (hUsub hw)];exact hw⟩
    · rintro ⟨hz,hGz⟩
      exact ⟨G z,hGz,hIinv.1 hz⟩
  have hUeq : L.U=f⁻¹' D := by
    refine subset_antisymm (fun z hz=>mem_image_of_mem _ hz) ?_
    have hcD : c∈D := by rw [←criticalIter_zero (by omega:0<d) c];exact mem_image_of_mem _ h0U
    have hcon:=critical_preimage_connected hd c hDo hDc hcD
    have hsub : f⁻¹' D⊆F⁻¹' L.V:=fun z hz=>by rw [mem_preimage,hFf];exact hGbij.mapsTo hz
    rw [hU]
    exact hcon.subset_connectedComponentIn (mem_image_of_mem f h0U) hsub
  have hMaps : ∀ z∈D',F z∈D := by
    intro z hz
    rw [hFf']
    exact mem_image_of_mem _ ((hD'eq z).mp hz).2
  have hProper : ∀ z∈closure D',F z∈D→z∈D' := by
    intro z hz hFz
    apply (hD'eq z).2
    refine ⟨hD'clD hz,?_⟩
    rw [hUeq,mem_preimage,←hFf']
    exact hFz
  have hGimK : G '' K₁=K₀ := by
    change G '' (f '' K₀)=K₀
    rw [image_image,show (fun z=>G (f z))=F from funext (fun z=>(hFf z).symm)]
    exact actual_return_image_little_fill hd L hU hVc hVb h0
  have hK₁D : K₁⊆D := image_mono (littleFill_subset_U L)
  have hK₁eq (z:ℂ) : z∈K₁ ↔ z∈D ∧ G z∈K₀ := by
    constructor
    · intro hz;exact ⟨hK₁D hz,hGimK ▸ mem_image_of_mem G hz⟩
    · rintro ⟨hz,hGz⟩
      obtain ⟨w,hw,he⟩ : G z∈G '' K₁ := hGimK.symm ▸ hGz
      exact (hGinj (hK₁D hw) hz he) ▸ hw
  have hComm : ∀ j:ℕ,∀ z:ℂ,G (F^[j] z)=F^[j] (G z) := by
    intro j z
    dsimp [G,F]
    rw [←iterate_mul,←iterate_add_apply,←iterate_add_apply,Nat.add_comm]
  have hK₁inv : ∀ z∈K₁,F z∈K₁ := by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨F w,littleFill_return_invariant L hw,?_⟩
    change f (f^[n] w) = f^[n] (f w)
    exact (iterate_succ_apply' f n w).symm.trans (iterate_succ_apply f n w)
  -- The actual forward invariance follows by commuting the iterates.
  have hFill : K₁={z|∀ j:ℕ,F^[j] z∈D'} := by
    ext z;constructor
    · intro hz j
      have h : F^[j] z∈K₁ := (show MapsTo F K₁ K₁ from fun z hz=>hK₁inv z hz).iterate j hz
      obtain ⟨hD,hK⟩ := (hK₁eq _).1 h
      exact (hD'eq _).2 ⟨hD,littleFill_subset_U L hK⟩
    · intro hz
      have hzD : z∈D := (hD'eq _).1 (by simpa using hz 0) |>.1
      apply (hK₁eq z).2
      refine ⟨hzD,?_⟩
      intro j
      rw [←hComm j z]
      exact ((hD'eq _).1 (hz j)).2
  have hFiber : ∀ v∈D\K₁,(D'∩F⁻¹' {v}).ncard=d := by
    intro v hv
    have hv0 : v≠c := by
      intro he
      apply hv.2
      rw [he,←criticalIter_zero (by omega:0<d) c]
      exact mem_image_of_mem f h0
    have hEv (z:ℂ) (hz:f z=v) : z∈L.U := by rw [hUeq,mem_preimage,hz];exact hv.1
    have hMapsF (z : {z:ℂ // z∈D'∩F⁻¹' {v}}) : f (G z)=v := by
      rw [←hFf'];exact z.2.2
    let e : {z:ℂ // z∈D'∩F⁻¹' {v}} ≃ {w:ℂ // f w=v} :=
      { toFun := fun z=>⟨G z,hMapsF z⟩
        invFun := fun w=>⟨I w,⟨⟨w,hEv w w.2,rfl⟩,by
          change F (I w)=v
          rw [hFf',hIinv.2 (hUsub (hEv w w.2)),w.2]⟩⟩
        left_inv := fun z=>Subtype.ext (hIinv.1 ((hD'eq z).1 z.2.1).1)
        right_inv := fun w=>Subtype.ext (hIinv.2 (hUsub (hEv w w.2))) }
    change Nat.card {z:ℂ // z∈D'∩F⁻¹' {v}}=d
    exact (Nat.card_congr e).trans (criticalIter_fiber_natCard d (by omega) c v hv0)
  obtain ⟨hKc,hKconn,hKfull,hKn⟩ := actual_little_fill_geometry hd hn L hU hVb hVf hSkip h0
  have hK₁c : IsCompact K₁ := hKc.image (by unfold f criticalIter;fun_prop)
  have hK₁conn : IsConnected K₁ := ⟨⟨f 0,mem_image_of_mem f h0⟩,hKconn.image _ (by unfold f criticalIter;fun_prop)⟩
  have hK₁full : IsPreconnected K₁ᶜ := by
    have hComp := little_phase_component hd L hKconn (i:=1) (by omega) (a:=f 0) (by simpa using mem_image_of_mem f h0)
    have he : K₁=connectedComponentIn (G⁻¹' K₀) (f 0) := by simpa [K₁,G,K₀] using hComp
    rw [he]
    exact compact_preimage_component_full (return_continuous d c (n-1)) (iterate_isOpenMap hd c (n-1)) hKc hKfull (he ▸ hK₁c.isBounded)
  have hK₁nontriv : K₁.Nontrivial := by
    obtain ⟨x,hx,y,hy,hne⟩:=hKn
    obtain ⟨u,hu,he⟩ : x∈G '' K₁ := hGimK.symm ▸ hx
    obtain ⟨v,hv,he'⟩ : y∈G '' K₁ := hGimK.symm ▸ hy
    exact ⟨u,hu,v,hv,fun h=>hne (he.symm.trans (h ▸ he'))⟩
  exact ⟨D,D',rfl,⟨by omega,hdo,hDo,hD'o,hD'c,hD'clD,hMaps,hProper,hFiber,hFill,hK₁conn,hK₁full,hK₁nontriv⟩⟩

/-- All other positive critical values, with repeats collapsed as a set. -/
def otherCriticalValues (d:ℕ) (c:ℂ) (n:ℕ):Set ℂ:=criticalOrbit d c '' Icc 2 n
lemma otherCriticalValues_finite (d:ℕ) (c:ℂ) (n:ℕ):(otherCriticalValues d c n).Finite:=
  (finite_Icc 2 n).image _

theorem actual_critical_values_cover {d n:ℕ} (hd:2≤d) {c:ℂ} (L:LittleReturn d c n)
    (h0:(0:ℂ)∈littleFill L) :
    ∀ z,(iteratedPolynomial d c n).derivative.eval z=0→
      (iteratedPolynomial d c n).eval z∈criticalIter d c '' littleFill L∪otherCriticalValues d c n := by
  intro z hz
  have h : (iteratedPolynomial d c n).eval z∈criticalValueSet d c n :=
    iterate_exact_critical_values hd c n ▸ mem_image_of_mem (iteratedPolynomial d c n).eval hz
  obtain ⟨i,hi,he⟩:=h
  by_cases hi1:i=1
  · subst i
    exact Or.inl ⟨0,h0,he⟩
  · have hi0 : 1 ≤ i := hi.1
    exact Or.inr ⟨i,⟨by omega,hi.2⟩,he⟩

end GeneralMultibrot.UnboundedPLYActualValuePhase
