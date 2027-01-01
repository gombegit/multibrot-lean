/-
Actual same-selected-lagged-leaf prefix families in the intermediate
source R.D. Complete second-sewn continuations are classified in
the genuine earlier original cap (via the proved embedding);
their actual subcurves pull back univalently and then project
to R.D. Failed second-sewn continuations are charged by the
true second-sewn annular width, over the SAME initial prefixes.
No global sewn projection degree/injectivity is assumed.
Source recovery, kernel revalidation pending.
-/
module
public import GeneralMultibrot.ActualDLDoubleSewnSelectedPrefix
public import GeneralMultibrot.ActualDLUnivalentRegistryPullback
public import GeneralMultibrot.ActualFilledReturnExactHeight
public import GeneralMultibrot.ActualDLSeriesRegistry
public import GeneralMultibrot.ActualDLLocalWidthComparison
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualDLDoubleSewnEmbedding GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
open GeneralMultibrot.ActualDLMaximalInitialLift GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLPhysicalSide
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.CanonicalActualRetainedLightWidth (actual_width_union_le)
namespace GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
set_option autoImplicit false
set_option maxHeartbeats 3400000
local notation "Ipar"=>Ioo (0:ℝ) 1

variable {κ:Type*}{p:ℕ}{V L B:Set ℂ}{K:Fin p→Set ℂ}{i:Fin p}
variable {r:ℝ}{q:ℂ→ℂ}{Y' K' B₀:Set ℂ}
variable {R:FilledEnd (V\⋃j,K j) (K i)}{T:FilledEnd Y' K'}{I:NestedInclusion R T}
variable {C:FilledEnd (R.D\R.H ''(K i∩L)) (R.H ''B)}
variable {A:PrefixSeed (r:=r) (q:=q) (B₀:=B₀) R T I C}
variable (P:κ→SelectedLaggedPrefix R T I C A)
variable (F:∀j,LiteralSecondPrefix (P j))

def sourceCurve (j:κ):Curve Ipar ℂ:=smoothCurve (F j).L.g (F j).L.gd.continuousOn
def actualPrefix (j:κ):Curve Ipar ℂ:=smoothCurve (P j).prefix (P j).prefixDiff.continuousOn
def Full (j:κ):Prop:=(F j).L.τ=(P j).s∧(F j).L.g 1∈C.D∧
  (I.G∘C.Q) ((F j).L.g 1)=targetLeaf q (P j).x (P j).s∧
  Tendsto (F j).L.g (𝓝[<] (1:ℝ)) (𝓝 ((F j).L.g 1))
def Esc (j:κ):Prop:=∀D:Set ℂ,IsCompact D→D⊆C.D→∀ᶠ t:ℝ in 𝓝[<] 1,(F j).L.g t∉D
def fullSource:Set (Curve Ipar ℂ):={γ|∃j,Full P F j∧γ=sourceCurve P F j}
def escapeSource:Set (Curve Ipar ℂ):={γ|∃j,Esc P F j∧γ=sourceCurve P F j}

theorem actual_complete_prefix_terminal (j:κ)(h:Full P F j):
    C.Q ((F j).L.g 1)=(P j).v (P j).s:=
  (F j).terminal h.1 h.2.1 h.2.2.2

theorem actual_full_source_family:SmoothFamilyIn C.D (fullSource P F):=by
  rintro γ ⟨j,hj,rfl⟩
  exact ⟨(F j).L.g,(F j).L.gd,(F j).L.gm,rfl⟩

theorem actual_escape_source_family (hPB:∀j,(P j).p∈B)
    (H:RingCoordinates C.D C.C):
    width volume (escapeSource P F)≤(ENNReal.ofReal H.h)⁻¹:=by
  refine actual_escaping_family_ring_width C.Dopen C.Dbounded.isCompact_closure C.Ccompact C.CD H _ ?_
  intro γ hγ
  obtain ⟨j,hj,rfl⟩:=hγ
  have hp:C.H (R.H ((P j).p))∈C.C:=C.HC ▸ mem_image_of_mem _ (mem_image_of_mem _ (hPB j))
  exact ⟨(F j).L.g,(F j).L.gd,(F j).L.gm,rfl,(F j).L.start.mono_right (nhds_le_nhdsSet hp),hj⟩

/-- The exact earlier source ring reservoir. Its bound can be
instantiated by two actual earlier global return heights
(1/A₀.h and 1/R.h), not by the absolute iterate degree.
Geometry needed for this bound is in the genuine local-width
comparison; the scalar addition alone is not a new width result. -/
theorem actual_double_sewn_reservoir {M E:ℝ}(hM:0≤M)(hE:0≤E)
    {A₀:FilledEnd (V\L) B}
    (hLocal:C.h⁻¹≤A₀.h⁻¹+R.h⁻¹)
    (hPrior:A₀.h⁻¹≤E*M)(hLag:R.h⁻¹≤E*M):
    C.h⁻¹≤(2*E)*M:=by linarith

/-- Prior sides/crossings in the chosen original earlier cap:
pull only the complete second-sewn prefixes through the proved
univalent embedding. The same C.Q maps all resulting literal
subcurves into the ACTUAL intermediate lagged source R.D.
Escaping lifts add one true C-ring width, and no extra global
multiplicity. The hypothesis hPrior remains the actual DL
fat/thin or spiral classification in the earlier original cap,
not a width inequality on a chosen independent path. -/
theorem actual_double_sewn_prior_registry
    (hPB:∀j,(P j).p∈B)
    (A₀:FilledEnd (V\L) B)(E₀:DoubleEmbedding i R C A₀)
    (H:RingCoordinates C.D C.C){M U Emax:ℝ}(hM:0≤M)(hU:0≤U)(hE:0≤Emax)
    (hR:H.h⁻¹≤Emax*M)
    {n Dmax m:ℕ}(S:Fin n→Set (Curve Ipar ℂ))(W:Set (Curve Ipar ℂ))
    (hS:∀j,SmoothFamilyIn A₀.D (S j))(hW:SmoothFamilyIn A₀.D W)
    (hSw:∀j,width volume (S j)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))
    (hWw:width volume W≤ENNReal.ofReal (U*(M+1)))
    (hPrior:∀γ∈smoothProjectedFamily E₀.Gd (fullSource P F),
      ∃δ∈W∪⋃j,S j,Subcurve γ δ):
    ∃(S':Fin n→Set (Curve Ipar ℂ))(W':Set (Curve Ipar ℂ)),
      (∀j,width volume (S' j)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)))∧
      width volume W'≤ENNReal.ofReal ((U+Emax)*(M+1))∧
      ∀j,∃δ∈W'∪⋃k,S' k,Subcurve (actualPrefix P j) δ:=by
  obtain ⟨S₁,W₁,hS₁,hW₁,hS₁w,hW₁w,hPrior₁⟩:=
    actual_univalent_registry_pullback C.Dopen A₀.Dopen E₀.Gd E₀.Gm E₀.Gi S
      (actual_full_source_family P F) hW hS hSw hWw hPrior
  obtain ⟨S₂,W₂,hS₂w,hW₂w,hPrior₂⟩:=actual_projected_finite_registry C.Dopen C.Qdiff C.Qregular S₁
    hW₁ hS₁ hS₁w hW₁w hPrior₁
  let X:=smoothProjectedFamily C.Qdiff (escapeSource P F)
  have hEscape:width volume X≤ENNReal.ofReal (Emax*M):=by
    refine (actual_smooth_projected_family_width C.Dopen C.Qdiff C.Qregular _).trans
      ((actual_escape_source_family P F hPB H).trans ?_)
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
        have hh : actualPrefix P j = smoothCurve (C.Q∘(F j).L.g)
            (C.Qdiff.continuousOn.comp (F j).L.gd.continuousOn (F j).L.gm) := smoothCurve_eqOn he
        rw [hh]
        exact hC
    obtain ⟨δ,hδ,hSub⟩:=hPrior₂ _ hC'
    exact ⟨δ,hδ.elim (fun hc=>Or.inl (Or.inr hc)) Or.inr,hSub⟩

end GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
