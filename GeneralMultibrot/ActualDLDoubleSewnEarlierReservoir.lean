/-
Correct lag-independent failed-prefix reservoir. A complete
first-lag leaf has actual compact terminal at the stopped
time, so the second-sewn escape projects as a genuine
escaping path to the earlier ORIGINAL source A₀.D.
The earlier cap starts at its actual embedded base compact;
the real annular width charges every failed path, and
univalent pullback then C.Q projection costs NO extra
multiplicity or entire lagged outer-cap width.
Source recovery, revalidation pending.
-/
module
public import GeneralMultibrot.ActualDLDoubleSewnEscapeReflection
public import GeneralMultibrot.ActualDLSmoothPullback
public import GeneralMultibrot.ActualDLSourcePrefixReservoir
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualDLDoubleSewnEmbedding GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
open GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLPhysicalSide GeneralMultibrot.ActualDLSmoothPullback
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.CanonicalActualRetainedLightWidth (actual_width_union_le)
namespace GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
set_option autoImplicit false
set_option maxHeartbeats 3300000
local notation "Ipar"=>Ioo (0:ℝ) 1

variable {κ:Type*}{p:ℕ}{V L B:Set ℂ}{K:Fin p→Set ℂ}{i:Fin p}
variable {r:ℝ}{q:ℂ→ℂ}{Y' K' B₀:Set ℂ}
variable {R:FilledEnd (V\⋃j,K j) (K i)}{T:FilledEnd Y' K'}{I₀:NestedInclusion R T}
variable {C:FilledEnd (R.D\R.H ''(K i∩L)) (R.H ''B)}
variable {A:PrefixSeed (r:=r) (q:=q) (B₀:=B₀) R T I₀ C}
variable (P:κ→SelectedLaggedPrefix R T I₀ C A)(F:∀j,LiteralSecondPrefix (P j))
variable (A₀:FilledEnd (V\L) B)(E:DoubleEmbedding i R C A₀)

include E in
theorem actual_second_escape_original_width
    (hB:B⊆K i∩L)(hLK:L⊆⋃j,K j)(hL:IsCompact L)(hKi:IsCompact (K i))
    {Bbase:Set ℂ}(hBc:IsCompact Bbase)(hBaseB:Bbase⊆B)
    (hPB:∀j,(P j).p∈Bbase)
    (H:RingCoordinates A₀.D (A₀.H ''Bbase)):
    width volume (escapeSource P F)≤(ENNReal.ofReal H.h)⁻¹:=by
  let Γ:=smoothProjectedFamily E.Gd (escapeSource P F)
  have hH:A₀.H ''Bbase⊆A₀.D:=(image_mono (hBaseB.trans A₀.KV)).trans A₀.HV
  have hOrig:width volume Γ≤(ENNReal.ofReal H.h)⁻¹:=by
    apply actual_escaping_family_ring_width A₀.Dopen A₀.Dbounded.isCompact_closure (hBc.image A₀.H.continuous) hH H
    intro γ hγ
    obtain ⟨g,gd,gm,⟨j,hEsc,hEq⟩,rfl⟩:=hγ
    have he:EqOn g (F j).L.g Ipar:=by
      intro t ht
      exact congrArg (fun δ:Curve Ipar ℂ=>δ.path ⟨t,ht⟩) hEq
    have hEq':EqOn (E.G∘g) (E.G∘(F j).L.g) Ipar:=fun t ht=>congrArg E.G (he ht)
    let a:=E.G∘(F j).L.g
    have ad:DifferentiableOn ℝ a Ipar:=(E.Gd.restrictScalars ℝ).comp (F j).L.gd (F j).L.gm
    have am:MapsTo a Ipar A₀.D:=E.Gm.comp (F j).L.gm
    have hp:(P j).p∈B:=hBaseB (hPB j)
    have hCap:C.H (R.H (P j).p)∈C.D:=C.CD (C.HC ▸ mem_image_of_mem _ (mem_image_of_mem _ hp))
    have hStart:Tendsto a (𝓝[>] (0:ℝ)) (𝓝 (A₀.H (P j).p)):=by
      rw [←E.cap _ hp]
      exact (E.Gd.continuousOn.continuousAt (C.Dopen.mem_nhds hCap)).tendsto.comp (F j).L.start
    exact ⟨a,ad,am,smoothCurve_eqOn hEq',
      hStart.mono_right (nhds_le_nhdsSet (mem_image_of_mem _ (hPB j))),
      actual_double_sewn_escape_maps_to_original hB hLK hL hKi A₀ E (P j) (F j) hEsc⟩
  have hReg:∀z∈C.D,deriv E.G z≠0:=fun z hz=>TauCeti.deriv_ne_zero_of_injOn E.Gd C.Dopen E.Gi hz
  have hInj:Injective (fun z:C.D=>E.G z):=fun z w he=>Subtype.ext (E.Gi z.2 w.2 he)
  have hCard(b:ℂ):((fun z:C.D=>E.G z)⁻¹'{b}).encard≤1:=
    Set.encard_le_one_iff.2 (fun z w hz hw=>hInj (hz.trans hw.symm))
  have hLower:=actual_smooth_pullback_width C.Dopen E.Gd hReg 1 (by norm_num) hCard
    (escapeSource P F) Γ (by
      intro γ hγ
      obtain ⟨j,hEsc,rfl⟩:=hγ
      exact ⟨(F j).L.g,(F j).L.gd,(F j).L.gm,rfl,
        ⟨(F j).L.g,(F j).L.gd,(F j).L.gm,⟨j,hEsc,rfl⟩,rfl⟩⟩)
  exact (show width volume (escapeSource P F)≤width volume Γ from by simpa using hLower).trans hOrig

/-- The actual selected prefix registry uses ONLY the true
earlier ORIGINAL source width. All complete projected prefixes
still use exact same-literal physical side classes as before.
No additional dependence on lag or desired retained mass. -/
theorem actual_double_sewn_prior_registry_earlier
    (hB:B⊆K i∩L)(hLK:L⊆⋃j,K j)(hL:IsCompact L)(hKi:IsCompact (K i))
    {Bbase:Set ℂ}(hBc:IsCompact Bbase)(hBaseB:Bbase⊆B)(hPB:∀j,(P j).p∈Bbase)
    (H:RingCoordinates A₀.D (A₀.H ''Bbase)){M U Emax:ℝ}(hM:0≤M)(hU:0≤U)(hE:0≤Emax)
    (hR:H.h⁻¹≤Emax*M)
    {n Dmax m:ℕ}(S:Fin n→Set (Curve Ipar ℂ))(W:Set (Curve Ipar ℂ))
    (hS:∀j,SmoothFamilyIn A₀.D (S j))(hW:SmoothFamilyIn A₀.D W)
    (hSw:∀j,width volume (S j)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))
    (hWw:width volume W≤ENNReal.ofReal (U*(M+1)))
    (hPrior:∀γ∈smoothProjectedFamily E.Gd (fullSource P F),
      ∃δ∈W∪⋃j,S j,Subcurve γ δ):
    ∃(S':Fin n→Set (Curve Ipar ℂ))(W':Set (Curve Ipar ℂ)),
      (∀j,width volume (S' j)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      width volume W'≤ENNReal.ofReal ((U+Emax)*(M+1))∧
      ∀j,∃δ∈W'∪⋃k,S' k,Subcurve (actualPrefix P j) δ:=by
  obtain ⟨S₁,W₁,hS₁,hW₁,hS₁w,hW₁w,hPrior₁⟩:=
    actual_univalent_registry_pullback C.Dopen A₀.Dopen E.Gd E.Gm E.Gi S
      (actual_full_source_family P F) hW hS hSw hWw hPrior
  obtain ⟨S₂,W₂,hS₂w,hW₂w,hPrior₂⟩:=actual_projected_finite_registry C.Dopen C.Qdiff C.Qregular S₁
    hW₁ hS₁ hS₁w hW₁w hPrior₁
  let X:=smoothProjectedFamily C.Qdiff (escapeSource P F)
  have hEscape:width volume X≤ENNReal.ofReal (Emax*M):=by
    refine (actual_smooth_projected_family_width C.Dopen C.Qdiff C.Qregular _).trans
      ((actual_second_escape_original_width P F A₀ E hB hLK hL hKi hBc hBaseB hPB H).trans ?_)
    rw [←ENNReal.ofReal_inv_of_pos H.chart.af.h_pos]
    exact ENNReal.ofReal_le_ofReal hR
  have hSum:width volume (X∪W₂)≤ENNReal.ofReal ((U+Emax)*(M+1)):=by
    refine (actual_width_union_le _ _).trans ((add_le_add hEscape hW₂w).trans ?_)
    rw [←ENNReal.ofReal_add (mul_nonneg hE hM) (mul_nonneg hU (by linarith))]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  refine ⟨S₂,X∪W₂,hS₂w,hSum,?_⟩
  intro j
  rcases (F j).L.outcome with hEsc|hFull
  · refine ⟨smoothCurve (C.Q∘(F j).L.g) (C.Qdiff.continuousOn.comp (F j).L.gd.continuousOn (F j).L.gm),
      Or.inl (Or.inl ?_),(F j).overflow⟩
    exact ⟨(F j).L.g,(F j).L.gd,(F j).L.gm,⟨j,hEsc,rfl⟩,rfl⟩
  · have hC:smoothCurve (C.Q∘(F j).L.g) (C.Qdiff.continuousOn.comp (F j).L.gd.continuousOn (F j).L.gm)
        ∈smoothProjectedFamily C.Qdiff (fullSource P F):=
      ⟨(F j).L.g,(F j).L.gd,(F j).L.gm,⟨j,hFull,rfl⟩,rfl⟩
    have he:EqOn (P j).prefix (C.Q∘(F j).L.g) Ipar:=by
      intro t ht
      have hh:=(F j).physical t ht
      rw [hFull.1] at hh
      exact hh.symm
    have hC':actualPrefix P j∈smoothProjectedFamily C.Qdiff (fullSource P F):=
      by
        have eq : actualPrefix P j = smoothCurve (C.Q∘(F j).L.g)
          (C.Qdiff.continuousOn.comp (F j).L.gd.continuousOn (F j).L.gm) := smoothCurve_eqOn he
        rw [eq]
        exact hC
    obtain ⟨δ,hδ,hSub⟩:=hPrior₂ _ hC'
    exact ⟨δ,hδ.elim (fun hc=>Or.inl (Or.inr hc)) Or.inr,hSub⟩

end GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
