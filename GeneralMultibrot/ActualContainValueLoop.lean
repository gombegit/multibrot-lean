/- Actual §12.4 assembled physical small-Julia value-loop interface. From the true center cap, actual transported labels and critical-orbit marks, this proves containment of the entire terminal little fill and a true short positive peripheral representative in the complement of precisely the other critical values. -/
module
public import GeneralMultibrot.ActualContainMarking
public import GeneralMultibrot.ActualContainLoopTransfer
public import GeneralMultibrot.UnboundedPLYActualValueLoop
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
namespace GeneralMultibrot.ActualContain
open GeneralMultibrot.Slod
open GeneralMultibrot.ActualContainLoopMotion
open GeneralMultibrot.UnboundedActualCenterCurveLabel
open GeneralMultibrot.UnboundedActualBoundaryStepMotion
open GeneralMultibrot.UnboundedActualMotionBoundaryLabels
open GeneralMultibrot.UnboundedActualMotionBoundaryProfile
open GeneralMultibrot.ActualMovingDepthFamily
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.UnboundedPLYExterior
open GeneralMultibrot.UnboundedPLYActualValuePhase
open GeneralMultibrot.UnboundedPLYLoopMetric
open GeneralMultibrot.UnboundedPLYEnclosingLoop
open GeneralMultibrot.UnboundedPLYActualAnnulus
open GeneralMultibrot.UnboundedPLYMarkedNet
open GeneralMultibrot.CanonicalFullContinuum (exterior_pair_exists)
set_option maxHeartbeats 2800000

lemma actual_mark_images {d n:ℕ}{c:ℂ}{H:ℂ≃ₜℂ}{p:ℕ → ℂ}
    (hMarks:∀i:ℕ,0 < i → i ≤ n → H (p i)=criticalOrbit d c i):
    H '' (p '' Icc 2 n)=otherCriticalValues d c n:=by
  rw [otherCriticalValues,image_image]
  apply image_congr
  intro i hi
  have hi2 : 2 ≤ i := hi.1
  exact hMarks i (by omega) hi.2

lemma puncture_enclosing {P A E:Set ℂ}{γ:ℝ → ℂ}(h:Enclosing P A γ)(hE:E⊆A):Enclosing P E γ:=
  ⟨h.cont,h.closed,h.inj,fun t ht=>compl_subset_compl.2 (union_subset_union_right _ hE) (h.avoid t ht),h.inside,
    fun z hz=>h.outside z (hE hz)⟩

/-- True terminal loop. The set of punctures at the center consists
of the actual inverse marks p_i, not the orbit centers themselves.
The available center loop avoids the full union of enclosing disks;
this is stronger than needed, so its length decreases in the puncture domain. -/
theorem actual_value_loop_from_cap_transport {d n l:ℕ}(hd:2≤d)(hn:0<n)
    {c α:ℂ → ℂ}{μ:ℂ}{a b:ℝ}(hab:a<b)(hc0:c 0∈multibrotSet d)(hcμ:c μ∈multibrotSet d)
    {U A₀:Set ℂ}(hUo:IsOpen U)(hUb:Bornology.IsBounded U)(hUc:IsConnected U)
    {J:ℝ → ℂ}{T:Set ℝ}(C:CenterCurve hd (c 0) (l*n) a b (α 0) U J T)
    (hα0:(criticalIter d (c 0))^[n] (α 0)=α 0)
    (M:ℕ → Motion)(s:ℕ → ℂ)(hs:∀j,‖s j‖≤1/2)(N:ℕ)(p:ℕ → ℂ)
    (hMarks:∀i:ℕ,0 < i → i ≤ n → totalMotion M s N (p i)=criticalOrbit d (c μ) i)
    (hp1:p 1∈U)(hPunct:p '' Icc 2 n⊆A₀)(hY:IsOpen (closure U∪A₀)ᶜ)
    {γ:ℝ → ℂ}(hγ:Enclosing (closure U) A₀ γ)(hSmooth:PwSmooth γ)
    {B:ℝ}(hB:0≤B)(hLen:len (closure U∪A₀)ᶜ γ≤ENNReal.ofReal B)
    {Y:Bool → ℝ → ℂ → ℂ}{ιW:Type*}{w:ιW → ℂ → ℂ}
    (CarryAll:Carry d (l*n) c
      (Lab.val (roofProfile hd c a b) (fun σ τ ν=>dynamicalDepthPoint d hd (c ν) (pairAngle a b σ) τ) α)
      (Lab.val (roofProfile hd c a b) Y α) w 0 μ (totalMotion M s N))
    (L:LittleReturn d (c μ) n)
    (hU:L.U=connectedComponentIn (((criticalIter d (c μ))^[n])⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:Bornology.IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀ z∈L.U,∀i:ℕ,0 < i → i < n → (criticalIter d (c μ))^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L)
    (hα:α μ∈criticalIter d (c μ) '' littleFill L)
    (hNC:IsPreconnected ((criticalIter d (c μ) '' littleFill L)\{α μ}))
    (hαZ:∀j:ℕ,0<j → j≤l*n → α μ≠criticalOrbit d (c μ) j)
    (hYc:∀σ,ContinuousOn (fun t=>Y σ t μ) (Ioi 0))
    (hYG:∀σ t,0<t  →  greenPotential d (c μ) (Y σ t μ)=(d:ℝ)^(-t))
    (hYb:∀σ t,0<t → (criticalIter d (c μ))^[n] (Y σ (t+n) μ)=Y σ t μ)
    (hYl:∀σ,Tendsto (fun t=>Y σ t μ) atTop (𝓝 (α μ))):
    let K:=criticalIter d (c μ) '' littleFill L
    K⊆totalMotion M s N '' closure U∧
    ∃φ Θ:ℂ → ℂ,Ext K φ Θ∧∃β:ℝ → ℂ,PwSmooth β∧
      MarkedLoop (K∪otherCriticalValues d (c μ) n)ᶜ φ β∧
      len (K∪otherCriticalValues d (c μ) n)ᶜ β≤ENNReal.ofReal (loopFactor^N*(1+B)-1):=by
  dsimp only
  let K:=criticalIter d (c μ) '' littleFill L
  obtain ⟨D,D',-,V⟩:=actual_critical_value_dyn hd hn L hU hVc hVb hVf hSkip h0
  obtain ⟨φ,Θ,X₀⟩:=exterior_pair_exists V.isCompact_K V.conn.isPreconnected V.full V.nontriv
  have X:Ext K φ Θ:=⟨X₀⟩
  have hMarked:=actual_carried_marked_contour hd hn hab hc0 hcμ C hα0 CarryAll V hα hNC hαZ hYc hYG hYb hYl
  have hseed:totalMotion M s N (p 1)∈K:=by
    rw [hMarks 1 one_pos hn]
    exact ⟨0,h0,rfl⟩
  have hKP:=actual_cap_transport_contains hUo hUb hUc C.cont C.closed C.inj C.frontier M s hs N V X hMarked hp1 hseed
  have hJord:TauCeti.IsJordanDomain U:=⟨hUo,hUc,hUb,C.frontier ▸ TauCeti.isJordanCurve_image_Icc one_pos C.cont C.closed C.inj⟩
  obtain ⟨hPc,hPconn,hPfull,hPnon⟩:=GeneralMultibrot.ActualJordanRingHeight.jordan_closure_full_nontrivial hJord
  let E:=p '' Icc 2 n
  have hEf:E.Finite:=(finite_Icc 2 n).image _
  have hEncl:=puncture_enclosing hγ hPunct
  have hLen':len (closure U∪E)ᶜ γ≤ENNReal.ofReal B:=
    (len_mono_domain hY (compl_subset_compl.2 (union_subset_union_right _ hPunct)) hγ.avoid).trans hLen
  obtain ⟨β,hβ,hmark,hcost⟩:=actual_short_loop_transfer hPc hUc.closure hPfull hPnon hEf M s hs N X V.conn.nonempty hKP hEncl hSmooth hB hLen'
  have hE:=actual_mark_images (d:=d) (n:=n) hMarks
  rw [hE] at hmark hcost
  exact ⟨hKP,φ,Θ,X,β,hβ,hmark,hcost⟩

end GeneralMultibrot.ActualContain
