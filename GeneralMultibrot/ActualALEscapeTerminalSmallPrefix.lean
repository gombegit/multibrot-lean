/- Recovery reconstruction: bound the whole escaping original family
by the true width of one source filled annulus, separately for each
actual original rectangle. Complete positive-time terminal escapes
are included. No covering degree of the inclusion is charged. -/
module
public import GeneralMultibrot.ActualALEscapeTerminalLabels
public import GeneralMultibrot.ActualDLFilledCrossingWidth
public import GeneralMultibrot.ActualDLAnnularEscape
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory Bornology
open scoped Classical ENNReal
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualDLMaximalInitialLift GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualALIncompletePrefix GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualAnnularHeightCoordinate GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.ActualDLVerticalMeasure GeneralMultibrot.ActualDLCoreLiftWidth
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLWaveArcAssembly
namespace GeneralMultibrot.ActualALEscapeTerminalSmallPrefix
set_option autoImplicit false
set_option maxHeartbeats 2700000
local notation "Ipar"=>Ioo (0:ℝ) 1
variable {Y K:Set ℂ}(A:FilledEnd Y K)(hKconn:IsPreconnected K)(hKfull:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
variable {B:ℝ}{q ι:ℂ→ℂ}(L:MarkedInitialLift B q ι A.D)
variable (hInj:InjOn q (Bx B))
variable {Bad:Set ℝ}(hBad:MeasurableSet Bad)(hSub:Bad⊆Ioo 0 B)
variable (hMax:∀x∈Bad,∃τ:ℝ,0<τ∧τ≤1∧fiber L x=Ioo 0 τ∧
  ∀C:Set ℂ,IsCompact C→C⊆A.D→∀ᶠ t:ℝ in 𝓝[<] τ,L.endpoint (linePt x t)∉C)
variable (hLow:∀x∈Bad,Tendsto (fun t:ℝ=>L.endpoint (linePt x t)) (𝓝[>] 0) (𝓝ˢ A.C))

/-- The entire affine maximal prefix has the true escape property,
not only its values below some artificial cutoff. -/
theorem actual_normalized_escape {x τ:ℝ}(hτ:0<τ)
    (hE:∀C:Set ℂ,IsCompact C→C⊆A.D→∀ᶠ t:ℝ in 𝓝[<] τ,L.endpoint (linePt x t)∉C):
    ∀C:Set ℂ,IsCompact C→C⊆A.D→∀ᶠ t:ℝ in 𝓝[<] 1,normalizedLift L x τ t∉C:=by
  intro C hC hCD
  have hT:Tendsto (fun t:ℝ=>τ*t) (𝓝[<] (1:ℝ)) (𝓝[<] τ):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have hC:Continuous (fun t:ℝ=>τ*t):=continuous_const.mul continuous_id
      have hAt : Tendsto (fun t:ℝ=>τ*t) (𝓝 (1:ℝ)) (𝓝 (τ*1)) := hC.continuousAt.tendsto
      simpa only[mul_one] using hAt.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1)
    · exact (show ∀ᶠ t:ℝ in 𝓝[<] (1:ℝ), t ∈ Iio (1:ℝ) from self_mem_nhdsWithin).mono
        (fun t ht=>mul_lt_of_lt_one_right hτ ht)
  exact hT.eventually (hE C hC hCD)

theorem actual_normalized_low {x τ:ℝ}(hτ:0<τ)
    (hL:Tendsto (fun t:ℝ=>L.endpoint (linePt x t)) (𝓝[>] 0) (𝓝ˢ A.C)):
    Tendsto (normalizedLift L x τ) (𝓝[>] (0:ℝ)) (𝓝ˢ A.C):=by
  apply hL.comp
  refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
  · have hC:Continuous (fun t:ℝ=>τ*t):=continuous_const.mul continuous_id
    have hAt : Tendsto (fun t:ℝ=>τ*t) (𝓝 (0:ℝ)) (𝓝 (τ*0)) := hC.continuousAt.tendsto
    simpa only[mul_zero] using hAt.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  · exact (show ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ), t ∈ Ioi (0:ℝ) from self_mem_nhdsWithin).mono (fun t ht=>mul_pos hτ ht)

include hKconn hKfull hKn hInj hBad hSub hMax hLow in
theorem actual_single_escaping_label_width:volume Bad≤(ENNReal.ofReal A.h)⁻¹:=by
  obtain ⟨R,hR⟩:=actual_filled_cap_ring_coordinates A hKconn hKfull hKn
  let C:Set (Curve Ipar ℂ):={γ|∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar),
    MapsTo g Ipar A.D∧γ=smoothCurve g gd.continuousOn∧
    Tendsto g (𝓝[>] (0:ℝ)) (𝓝ˢ A.C)∧
    ∀U:Set ℂ,IsCompact U→U⊆A.D→∀ᶠ t:ℝ in 𝓝[<] 1,g t∉U}
  let H:Set (Curve Ipar ℂ):={γ|∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar A.D),
    smoothCurve g gd.continuousOn∈C∧γ=smoothCurve (ι∘g) (L.fdiff.continuousOn.comp gd.continuousOn gm)}
  have hW:width volume (leafFamily L.qdiff Bad hSub)≤width volume H:=by
    apply actual_subcurve_family_mono
    intro γ hγ
    obtain ⟨x,hx,hxI,rfl⟩:=hγ
    obtain ⟨τ,hτ,hτ1,hInt,hEsc⟩:=hMax x hx
    have hNon:(fiber L x).Nonempty:=by rw[hInt];exact nonempty_Ioo.2 hτ
    obtain ⟨τ',hτ',hτ'1,hInt',gd,gm,hRel,hSub',_⟩:=actual_maximal_normalized_lift L hxI hNon
    have he:τ'=τ:=by
      apply le_antisymm
      · by_contra! h
        have hv:(τ'+τ)/2∈Ioo (0:ℝ) τ':=by constructor <;> linarith
        rw[←hInt',hInt] at hv
        linarith[hv.2]
      · by_contra! h
        have hv:(τ'+τ)/2∈Ioo (0:ℝ) τ:=by constructor <;> linarith
        rw[←hInt,hInt'] at hv
        linarith[hv.2]
    subst τ'
    let g:=normalizedLift L x τ
    refine ⟨smoothCurve (ι∘g) (L.fdiff.continuousOn.comp gd.continuousOn gm),
      ⟨g,gd,gm,⟨g,gd,gm,rfl,actual_normalized_low A L hτ (hLow x hx),
        actual_normalized_escape A L hτ hEsc⟩,rfl⟩,?_⟩
    exact hSub'
  have hC:width volume C≤(ENNReal.ofReal R.h)⁻¹:=
    actual_escaping_family_ring_width A.Dopen A.Dbounded.isCompact_closure A.Ccompact A.CD R C (fun _ h=>h)
  rw[←actual_smooth_leaf_width L.qdiff hInj Bad hSub hBad]
  exact hW.trans ((actual_smooth_lift_width_lower A.Dopen L.fdiff L.fregular H C (fun _ h=>h)).trans (hR ▸ hC))

variable {m:ℕ}{X:Fin m→ℝ}{Q:Fin m→ℂ→ℂ}{G:ℂ→ℂ}
variable (Lift:∀i,MarkedInitialLift (X i) (Q i) G A.D)
variable {S₀:Set (Fin m×ℝ)}(hS:MeasurableSet S₀)(hSS:S₀⊆Lv X)
variable (hQi:∀i,InjOn (Q i) (Bx (X i)))
variable (hEscape:∀ell∈S₀,∃τ:ℝ,0<τ∧τ≤1∧fiber (Lift ell.1) ell.2=Ioo 0 τ∧
  ∀C:Set ℂ,IsCompact C→C⊆A.D→∀ᶠ t:ℝ in 𝓝[<] τ,(Lift ell.1).endpoint (linePt ell.2 t)∉C)
variable (hStart:∀ell∈S₀,Tendsto (fun t:ℝ=>(Lift ell.1).endpoint (linePt ell.2 t)) (𝓝[>] 0) (𝓝ˢ A.C))

include hKconn hKfull hKn hS hSS hQi hEscape hStart in
theorem actual_escaping_family_small_prefix:
    (lm X).real S₀≤m*A.h⁻¹:=by
  have hSlices(i:Fin m):volume {x:ℝ|(i,x)∈S₀}≤(ENNReal.ofReal A.h)⁻¹:=by
    let B:= {x:ℝ|(i,x)∈S₀}
    exact actual_single_escaping_label_width A hKconn hKfull hKn (Lift i) (hQi i)
      (hS.preimage (measurable_const.prodMk measurable_id))
      (fun x hx=>hSS hx) (fun x hx=>hEscape (i,x) hx)
      (fun x hx=>hStart (i,x) hx)
  have hMass:lm X S₀≤(m:ℝ≥0∞)*(ENNReal.ofReal A.h)⁻¹:=by
    rw[lm_apply hS]
    calc
      _≤∑i:Fin m,(ENNReal.ofReal A.h)⁻¹:=Finset.sum_le_sum fun i _=>
        (measure_mono (inter_subset_left : {x:ℝ|(i,x)∈S₀} ∩ Ioo 0 (X i) ⊆ {x:ℝ|(i,x)∈S₀})).trans (hSlices i)
      _=(m:ℝ≥0∞)*(ENNReal.ofReal A.h)⁻¹:=by simp
  have hn:(ENNReal.ofReal A.h)⁻¹≠⊤:=ENNReal.inv_ne_top.2 ((ENNReal.ofReal_pos.2 A.U.af.h_pos).ne')
  have hFin:(m:ℝ≥0∞)*(ENNReal.ofReal A.h)⁻¹≠⊤:=ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) hn
  have he:=ENNReal.toReal_mono hFin hMass
  simpa[measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal A.U.af.h_pos.le] using he

end GeneralMultibrot.ActualALEscapeTerminalSmallPrefix
