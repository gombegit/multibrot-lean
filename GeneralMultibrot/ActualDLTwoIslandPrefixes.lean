/-
Step3 family budget on actual physical prefixes that meet both
fixed fine islands. Only the two possible INITIAL islands are
charged, regardless of how many other inverse islands exist.
-/
module
public import GeneralMultibrot.ActualDLDifferentIslandGap
public import GeneralMultibrot.ActualDLFilledCrossingLocalBudget
public import GeneralMultibrot.ActualDLWaveArcAssembly
public import GeneralMultibrot.CanonicalActualRetainedLightWidth

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory unitInterval
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLWaveArcAssembly (actual_subcurve_family_mono)
open GeneralMultibrot.CanonicalActualRetainedLightWidth (actual_width_union_le)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1700000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- The literal family of smooth crossings starting at K and
ending outside K in the excluded physical obstacle union. -/
def differentIslandFamily (Y K:Set ℂ):Set (Curve Ipar ℂ):=
  {γ|∃(p q:ℂ)(β:Path p q)(βd:DifferentiableOn ℝ β.extend Ipar),
    p∈K∧q∉K∧q∉Y∧(∀t∈Ioo (0:I) 1,β t∈Y)∧γ=smoothCurve β.extend βd.continuousOn}

theorem actual_two_island_prefix_subcurve {ι:Type*}[Finite ι] {U:Set ℂ}
    (K:ι→Set ℂ)(hK:∀i,IsClosed (K i))(hDis:Pairwise fun i j=>Disjoint (K i) (K j))
    {i j:ι}(hne:i≠j){g:ℝ→ℂ}(gc:Continuous g)(gd:DifferentiableOn ℝ g Ipar)
    (gm:MapsTo g Ipar U){u v:ℝ}(hu:u∈Icc 0 1)(hv:v∈Icc 0 1)
    (hgu:g u∈K i)(hgv:g v∈K j):
    let Y:=U\⋃k,K k
    ∃β∈differentIslandFamily Y (K i)∪differentIslandFamily Y (K j),
      Subcurve (smoothCurve g gd.continuousOn) β:=by
  dsimp only
  have huv:u≠v:=fun he=>disjoint_left.1 (hDis hne) hgu (he.symm ▸ hgv)
  rcases lt_or_gt_of_ne huv with h|h
  · obtain ⟨k,_,p,q,β,βd,hp,hq,hqK,hqY,hβ,hSub⟩:=
      actual_different_island_affine_gap gc gd gm K hK hDis hne hu.1 h hv.2 hgu hgv
    exact ⟨smoothCurve β.extend βd.continuousOn,
      Or.inl ⟨p,q,β,βd,hp,hqK,hqY,hβ,rfl⟩,hSub⟩
  · obtain ⟨k,_,p,q,β,βd,hp,hq,hqK,hqY,hβ,hSub⟩:=
      actual_different_island_affine_gap gc gd gm K hK hDis hne.symm hv.1 h hu.2 hgv hgu
    exact ⟨smoothCurve β.extend βd.continuousOn,
      Or.inr ⟨p,q,β,βd,hp,hqK,hqY,hβ,rfl⟩,hSub⟩

/-- True two-source Step3 upper width, once the actual two
peripheral annular bounds have been derived. -/
theorem actual_two_island_prefix_family_budget {ι:Type*}[Finite ι] {U:Set ℂ}
    (K:ι→Set ℂ)(hK:∀i,IsClosed (K i))(hDis:Pairwise fun i j=>Disjoint (K i) (K j))
    {i j:ι}(hne:i≠j)(Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar),
      Continuous g∧MapsTo g Ipar U∧γ=smoothCurve g gd.continuousOn∧
      ∃u∈Icc (0:ℝ) 1,∃v∈Icc (0:ℝ) 1,g u∈K i∧g v∈K j)
    {M₀ M₁:ℝ}(h0:0≤M₀)(h1:0≤M₁)
    (hW₀:width volume (differentIslandFamily (U\⋃k,K k) (K i))≤ENNReal.ofReal M₀)
    (hW₁:width volume (differentIslandFamily (U\⋃k,K k) (K j))≤ENNReal.ofReal M₁):
    width volume Γ≤ENNReal.ofReal (M₀+M₁):=by
  have hLo:width volume Γ≤width volume
      (differentIslandFamily (U\⋃k,K k) (K i)∪differentIslandFamily (U\⋃k,K k) (K j)):=by
    apply actual_subcurve_family_mono
    intro γ hγ
    obtain ⟨g,gd,gc,gm,rfl,u,hu,v,hv,hgu,hgv⟩:=hΓ γ hγ
    exact actual_two_island_prefix_subcurve K hK hDis hne gc gd gm hu hv hgu hgv
  exact hLo.trans ((actual_width_union_le _ _).trans ((add_le_add hW₀ hW₁).trans_eq
    (ENNReal.ofReal_add h0 h1).symm))

end GeneralMultibrot.ActualDLRealAttachment
