/-
Actual maximal marked wave: for almost every transverse coordinate,
one literal normalized physical prefix starts at the compact source
and either escapes every compact subset or has actual physical two
endpoint completion at the source. No boundary LC is assumed.
-/
module
public import GeneralMultibrot.ActualDLWaveSeedStart
public import GeneralMultibrot.CanonicalActualPartialLiftLanding
public import GeneralMultibrot.ActualDLWaveAELowerWidth

@[expose] public section
open Set Filter Topology Function Complex Metric MeasureTheory Bornology unitInterval
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2000000
local notation "Ipar" => Ioo (0:ℝ) 1

structure ActualWaveLeafCase {B:ℝ}{q f:ℂ→ℂ}{D S₀:Set ℂ}
    (A:MarkedInitialLift B q f D)(x:ℝ)(hx:x∈Ioo 0 B) where
  g:ℝ→ℂ
  gd:DifferentiableOn ℝ g Ipar
  gm:MapsTo g Ipar D
  sub:Subcurve (smoothCurve (targetLeaf q x) (targetLeaf_diff A hx).continuousOn)
    (smoothCurve (f∘g) (A.fdiff.continuousOn.comp gd.continuousOn gm))
  avoid:MapsTo g Ipar (D\S₀)
  start:Tendsto g (𝓝[>] (0:ℝ)) (𝓝ˢ S₀)
  modes:(∀C:Set ℂ,IsCompact C→C⊆D→∀ᶠ t:ℝ in 𝓝[<] 1,g t∉C)∨
    ∃(p r:ℂ)(Γ:Path p r),p∈S₀∧r∈S₀∧
      (∀t∈Ipar,Γ.extend t=g t∧f (g t)=targetLeaf q x t)∧
      (∀ t∈Ioo (0:I) 1,Γ t∈D\S₀)

lemma actual_compact_limit_mem {S₀:Set ℂ}(hS:IsCompact S₀){l:Filter ℝ}[l.NeBot]
    {g:ℝ→ℂ}{p:ℂ}(hp:Tendsto g l (𝓝 p))(hSg:Tendsto g l (𝓝ˢ S₀)):p∈S₀:=by
  by_contra hNot
  have hd:Disjoint (𝓝ˢ S₀) (𝓝 p):=by
    have hD:=(SeparatedNhds.of_isCompact_isCompact hS
      (isCompact_singleton (x:=p)) (disjoint_singleton_right.mpr hNot)).disjoint_nhdsSet
    rwa [nhdsSet_singleton] at hD
  obtain ⟨U,hU,V,hV,hUV⟩:=Filter.disjoint_iff.mp hd
  obtain ⟨t,ht,ht'⟩:=((hSg.eventually hU).and (hp.eventually hV)).exists
  exact disjoint_left.mp hUV ht ht'

/-- Exactly the almost-everywhere physical lift completion needed
for a measured wave. The compact end is determined before any
horizontal/escape subdivision. -/
theorem actual_ae_maximal_wave_leaf_cases {B:ℝ}{q f:ℂ→ℂ}{D O S₀ T:Set ℂ}
    (A:MarkedInitialLift B q f D)(hDb:IsBounded D)(qi:InjOn q (Bx B))
    (hS:IsCompact S₀)(hSO:S₀⊆O)(hO:IsOpen O)(hOD:O⊆D)(hi:InjOn f O)
    (hST:f '' S₀=T)(hInv:D∩f⁻¹'T⊆S₀)(hAS:A.seed=(invFunOn f O)∘q)
    (hLow:∀x∈Ioo (0:ℝ) B,∃ε>0,∃s∈Ioo (0:ℝ) 1,
      ∀x'∈ball x ε,∀t∈Ioc 0 s,linePt x' t∈A.L)
    (hTarget:∀x∈Ioo (0:ℝ) B,
      Tendsto (targetLeaf q x) (𝓝[>] (0:ℝ)) (𝓝ˢ T)∧
      Tendsto (targetLeaf q x) (𝓝[<] (1:ℝ)) (𝓝ˢ T))
    (hAvoid:∀z∈Bx B,q z∉T):
    ∀ᵐ x ∂volume.restrict (Ioo 0 B),∀hx:x∈Ioo 0 B,Nonempty (ActualWaveLeafCase (S₀:=S₀) A x hx):=by
  filter_upwards [A.actual_ae_complete_source_limits hDb qi] with x hLim hx
  obtain ⟨τ,hτ,hτ1,hInt,gd,gm,hRel,hSub,hEsc⟩:=actual_maximal_normalized_lift A hx
    (actual_seed_nonempty A x hx (hLow x hx))
  let g:=normalizedLift A x τ
  have hgStart:Tendsto g (𝓝[>] (0:ℝ)) (𝓝ˢ S₀):=
    actual_wave_seed_start A hO hOD hi hSO hST hAS hx (hLow x hx) (hTarget x hx).1 hτ
  have hgAvoid:MapsTo g Ipar (D\S₀):=by
    intro t ht
    refine ⟨gm ht,?_⟩
    intro h
    have hVal:f (g t)∈T:=hST ▸ mem_image_of_mem f h
    rw [hRel t ht] at hVal
    have hTm:τ*t∈Ipar:=⟨mul_pos hτ ht.1,(mul_lt_mul_of_pos_left ht.2 hτ).trans_le (by simpa using hτ1)⟩
    have hLine:linePt x (τ*t)∈Bx B:=by
      change (linePt x (τ*t)).re∈Ioo 0 B∧(linePt x (τ*t)).im∈Ipar
      simpa only [linePt_re,linePt_im] using And.intro hx hTm
    exact hAvoid _ hLine hVal
  by_cases ht:τ<1
  · exact ⟨⟨g,gd,gm,hSub,hgAvoid,hgStart,Or.inl (hEsc ht)⟩⟩
  have hτEq:τ=1:=le_antisymm hτ1 (le_of_not_gt ht)
  have hComplete:fiber A x=Ipar:=by rw [hInt,hτEq]
  have hgEq:g=(fun t:ℝ=>A.endpoint (linePt x t)):=by funext t;simp [g,normalizedLift,hτEq]
  have hEnd:=actual_complete_lift_collar_or_escape A hComplete hS hSO hO hOD hi
    (hST.symm ▸ hInv) (hST.symm ▸ (hTarget x hx).2)
  rcases hEnd with hE|⟨_,hEnd⟩
  · exact ⟨⟨g,gd,gm,hSub,hgAvoid,hgStart,Or.inl (by simpa only [hgEq] using hE)⟩⟩
  have hGood:∀t∈Ipar,linePt x t∈A.Good:=fun t ht=>show t∈fiber A x from hComplete.symm ▸ ht
  obtain ⟨p,r,hp,hr⟩:=hLim hGood
  have hp':Tendsto g (𝓝[>] (0:ℝ)) (𝓝 p):=by simpa only [hgEq] using hp
  have hr':Tendsto g (𝓝[<] (1:ℝ)) (𝓝 r):=by simpa only [hgEq] using hr
  have hpS:=actual_compact_limit_mem hS hp' hgStart
  have hrS:=actual_compact_limit_mem hS hr' (show Tendsto g (𝓝[<] (1:ℝ)) (𝓝ˢ S₀) from hgEq.symm ▸ hEnd)
  let Γ:=Path.ofContinuousOnIoo (show (0:ℝ)<1 by norm_num) gd.continuousOn hp' hr'
  have hΓ:∀t∈Ipar,Γ.extend t=g t:=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    rw [show Γ (⟨t,ht.1.le,ht.2.le⟩:I)=g (AffineMap.lineMap (0:ℝ) 1 t) from
      Path.ofContinuousOnIoo_apply_of_mem_Ioo _ _ _ _ ht]
    simp [AffineMap.lineMap_apply_ring]
  refine ⟨⟨g,gd,gm,hSub,hgAvoid,hgStart,Or.inr ⟨p,r,Γ,hpS,hrS,?_,?_⟩⟩⟩
  · intro t ht
    have he:f (g t)=targetLeaf q x (τ*t):=hRel t ht
    have htEq:τ*t=t:=by rw [hτEq,one_mul]
    rw [htEq] at he
    exact ⟨hΓ t ht,he⟩
  · intro t ht
    have ht':(t:ℝ)∈Ipar:=ht
    have he:=hΓ (t:ℝ) ht'
    rw [Path.extend_apply _ t.2] at he
    rw [he]
    exact hgAvoid ht'

end GeneralMultibrot.ActualDLRealAttachment
