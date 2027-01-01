/-
Actual original-plane prefix lift dichotomy, now on concrete
physical curve families. Complete earlier prefixes have true
physical point endpoints and a simple smooth source path. Failed
prefixes are controlled by the genuine previous-level peripheral
annular width and W3, not by total-degree multiplication.
-/
module
public import GeneralMultibrot.ActualDLTruncatedPrefixLift
public import GeneralMultibrot.ActualDLProjectedRegistry

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory unitInterval
open scoped ENNReal
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLWaveArcAssembly (actual_subcurve_family_mono)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1800000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Genuine physical complete prefix path, with its original
point start and actual endpoint in the former source domain. -/
theorem TruncatedPrefixLift.complete_physical_prefix {B:ℝ}{q f:ℂ→ℂ}{D:Set ℂ}
    {A:MarkedInitialLift B q f D}{x s:ℝ}{hx:x∈Ioo 0 B}{hs:s∈Ioo 0 1}{p:ℂ}
    (L:TruncatedPrefixLift A hx hs p)(qi:InjOn q (Bx B))
    (hFull:L.τ=s∧L.g 1∈D∧f (L.g 1)=targetLeaf q x s∧Tendsto L.g (𝓝[<] (1:ℝ)) (𝓝 (L.g 1))):
    ∃P:PhysicalPrefix D (smoothCurve L.g L.gd.continuousOn),
      P.g 0=p∧P.g 1=L.g 1∧
      ∀t∈Ipar,f (P.g t)=targetPrefix q x s t:=by
  let β:=Path.ofContinuousOnIoo (show (0:ℝ)<1 by norm_num) L.gd.continuousOn L.start hFull.2.2.2
  have he:EqOn β.extend L.g Ipar:=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    rw [show β (⟨t,ht.1.le,ht.2.le⟩:I)=L.g (AffineMap.lineMap (0:ℝ) 1 t) from
      Path.ofContinuousOnIoo_apply_of_mem_Ioo _ _ _ _ ht]
    simp [AffineMap.lineMap_apply_ring]
  have βd:DifferentiableOn ℝ β.extend Ipar:=L.gd.congr he
  have βm:MapsTo β.extend Ipar D:=fun t ht=>(he ht).symm ▸ L.gm ht
  have hLine:∀t∈Ipar,linePt x (L.τ*t)∈Bx B:=by
    intro t ht
    have ht':L.τ*t∈Ipar:=⟨mul_pos L.τpos ht.1,
      (mul_lt_mul_of_pos_left ht.2 L.τpos).trans_le (by simpa using L.τle.trans hs.2.le)⟩
    change (linePt x (L.τ*t)).re∈Ioo 0 B∧(linePt x (L.τ*t)).im∈Ipar
    simpa [linePt_re,linePt_im] using And.intro hx ht'
  have βi:InjOn β.extend Ipar:=by
    intro a ha b hb hyp
    have hEq:f (L.g a)=f (L.g b):=by rw [←he ha,←he hb,hyp]
    rw [L.physical a ha,L.physical b hb] at hEq
    have hLineEq:=qi (hLine a ha) (hLine b hb) hEq
    have him:=congrArg Complex.im hLineEq
    rw [linePt_im,linePt_im] at him
    exact mul_left_cancel₀ L.τpos.ne' him
  let P:PhysicalPrefix D (smoothCurve L.g L.gd.continuousOn):=
    ⟨β.extend,β.continuous_extend,βd,βm,βi,(smoothCurve_eqOn he).symm⟩
  refine ⟨P,by simp [P,β],by simp [P,β],?_⟩
  intro t ht
  change f (β.extend t)=targetPrefix q x s t
  rw [he ht,L.physical t ht,hFull.1]
  rfl

def failedPrefixFamily {B:ℝ}{q f:ℂ→ℂ}{D:Set ℂ}
    (A:MarkedInitialLift B q f D)(K:Set ℂ):Set (Curve Ipar ℂ):=
  {γ|∃(x s:ℝ)(hx:x∈Ioo 0 B)(hs:s∈Ioo 0 1)(p:ℂ),p∈K∧
    ∃L:TruncatedPrefixLift A hx hs p,
      γ=smoothCurve (targetPrefix q x s) (targetPrefix_diff A hx hs.1 hs.2.le).continuousOn∧
      ∀C:Set ℂ,IsCompact C→C⊆D→∀ᶠ t:ℝ in 𝓝[<] 1,L.g t∉C}

def completePrefixFamily {B:ℝ}{q f:ℂ→ℂ}{D:Set ℂ}
    (A:MarkedInitialLift B q f D)(K:Set ℂ):Set (Curve Ipar ℂ):=
  {γ|∃(x s:ℝ)(hx:x∈Ioo 0 B)(hs:s∈Ioo 0 1)(p:ℂ),p∈K∧
    ∃L:TruncatedPrefixLift A hx hs p,
      γ=smoothCurve (targetPrefix q x s) (targetPrefix_diff A hx hs.1 hs.2.le).continuousOn∧
      L.τ=s∧L.g 1∈D∧f (L.g 1)=targetLeaf q x s∧Tendsto L.g (𝓝[<] (1:ℝ)) (𝓝 (L.g 1))}

/-- The actual failed prefix whole-family bound. -/
theorem actual_failed_truncated_prefix_width {B:ℝ}{q f:ℂ→ℂ}{D K:Set ℂ}
    (A:MarkedInitialLift B q f D)(hDc:IsCompact (closure D))(hK:IsCompact K)(hKD:K⊆D)
    (R:RingCoordinates D K):
    width volume (failedPrefixFamily A K)≤(ENNReal.ofReal R.h)⁻¹:=by
  let G:Set (Curve Ipar ℂ):={γ|∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar),
    MapsTo g Ipar D∧γ=smoothCurve g gd.continuousOn∧
    Tendsto g (𝓝[>] (0:ℝ)) (𝓝ˢ K)∧
    ∀C:Set ℂ,IsCompact C→C⊆D→∀ᶠ t:ℝ in 𝓝[<] 1,g t∉C}
  have hW:=actual_escaping_family_ring_width A.Dopen hDc hK hKD R G (fun γ hγ=>hγ)
  have hP:=actual_smooth_projected_family_width A.Dopen A.fdiff A.fregular G
  refine (actual_subcurve_family_mono (Δ:=smoothProjectedFamily A.fdiff G) ?_).trans (hP.trans hW)
  intro γ hγ
  obtain ⟨x,s,hx,hs,p,hp,L,rfl,hEscape⟩:=hγ
  exact ⟨_,⟨L.g,L.gd,L.gm,⟨L.g,L.gd,L.gm,rfl,L.start.mono_right (nhds_le_nhdsSet hp),hEscape⟩,rfl⟩,L.overflow⟩

/-- True complete prefix is the projected smooth curve of an
actual simple completed source path, with exact endpoint marks. -/
theorem actual_complete_truncated_prefix_source {B:ℝ}{q f:ℂ→ℂ}{D K:Set ℂ}
    (A:MarkedInitialLift B q f D)(qi:InjOn q (Bx B))
    {γ:Curve Ipar ℂ}(hγ:γ∈completePrefixFamily A K):
    ∃(δ:Curve Ipar ℂ)(P:PhysicalPrefix D δ),
      P.g 0∈K∧P.g 1∈D∧
      γ=smoothCurve (f∘P.g) (A.fdiff.continuousOn.comp P.diff.continuousOn P.maps):=by
  obtain ⟨x,s,hx,hs,p,hp,L,rfl,hFull⟩:=hγ
  obtain ⟨P,h0,h1,hRel⟩:=L.complete_physical_prefix qi hFull
  exact ⟨_,P,h0.symm ▸ hp,h1.symm ▸ hFull.2.1,
    smoothCurve_eqOn (fun t ht=>(hRel t ht).symm)⟩

/-- Every original physical earlier vertical prefix, seeded at its
actual old cap point, admits the whole genuine lift dichotomy. -/
theorem actual_truncated_prefix_family_partition {B:ℝ}{q f:ℂ→ℂ}{D O K:Set ℂ}
    (A:MarkedInitialLift B q f D)(hO:IsOpen O)(hOD:O⊆D)(hi:InjOn f O)
    (hAS:A.seed=(invFunOn f O)∘q)(hKO:K⊆O)
    (Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃(x s:ℝ)(hx:x∈Ioo 0 B)(hs:s∈Ioo 0 1)(p:ℂ),
      p∈K∧γ=smoothCurve (targetPrefix q x s) (targetPrefix_diff A hx hs.1 hs.2.le).continuousOn∧
      (∃ε>0,∃t∈Ioo (0:ℝ) 1,∀x'∈Metric.ball x ε,∀r∈Ioc 0 t,linePt x' r∈A.L)∧
      Tendsto (targetLeaf q x) (𝓝[>] (0:ℝ)) (𝓝 (f p))):
    Γ⊆failedPrefixFamily A K∪completePrefixFamily A K:=by
  intro γ hγ
  obtain ⟨x,s,hx,hs,p,hp,rfl,hLow,hStart⟩:=hΓ γ hγ
  obtain ⟨L⟩:=actual_truncated_marked_prefix_lift A hO hOD hi hAS (hKO hp) hx hs hLow hStart
  rcases L.outcome with h|h
  · exact Or.inl ⟨x,s,hx,hs,p,hp,L,rfl,h⟩
  · exact Or.inr ⟨x,s,hx,hs,p,hp,L,rfl,h⟩

end GeneralMultibrot.ActualDLRealAttachment
