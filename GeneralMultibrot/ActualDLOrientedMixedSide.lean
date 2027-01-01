/-
Orientation-independent mixed DL5 source arc (including the spiral
case): each endpoint may be an old ideal mark or an actual added
attached component. Select one actual free side between the real
marks and preserve the same original physical prefix via the
literal affine reversal if necessary.
-/
module
public import GeneralMultibrot.ActualDLMixedPhysicalCrossing
public import GeneralMultibrot.ActualDLSubcurveChain

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1700000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- One actual endpoint and its physical real attachment mark. -/
def MixedContactLabel {U K T:Set ℂ}(A:RingCoordinates U K)
    (R:ReflectedOrdinaryEnd A.theta A.P A.h)(x:ℝ)(w:ℂ):Prop:=
  w=(x:ℂ)∨∃D:LiftedAttachment T K (U\K) A.theta A.P A.h R,
    w∈S A.h∧A.P w∈T\K∧w∈D.region∧D.mark=x

lemma actual_mixed_contact_left {U K T:Set ℂ}(A:RingCoordinates U K)
    (R:ReflectedOrdinaryEnd A.theta A.P A.h){x a:ℝ}{w:ℂ}
    (h:MixedContactLabel (T:=T) A R x w)(hxa:x≤a):
    w=(x:ℂ)∨(w∈S A.h∧A.P w∈T\K∧
      w∈leftAttachmentRegions (T:=T) (K:=K) (Y:=U\K) R a):=by
  rcases h with he|⟨D,hw,hP,hD,hMark⟩
  · exact Or.inl he
  · exact Or.inr ⟨hw,hP,mem_iUnion.mpr ⟨⟨D,hMark.trans_le hxa⟩,hD⟩⟩

lemma actual_mixed_contact_right {U K T:Set ℂ}(A:RingCoordinates U K)
    (R:ReflectedOrdinaryEnd A.theta A.P A.h){x a:ℝ}{w:ℂ}
    (h:MixedContactLabel (T:=T) A R x w)(hax:a≤x):
    w=(x:ℂ)∨(w∈S A.h∧A.P w∈T\K∧
      w∈rightAttachmentRegions (T:=T) (K:=K) (Y:=U\K) R a):=by
  rcases h with he|⟨D,hw,hP,hD,hMark⟩
  · exact Or.inl he
  · exact Or.inr ⟨hw,hP,mem_iUnion.mpr ⟨⟨D,hax.trans_eq hMark.symm⟩,hD⟩⟩

structure OrientedMixedSideWitness {U K T:Set ℂ}(A:RingCoordinates U K)(B:RingCoordinates U T)
    (b:ℝ→ℝ)(u v:ℝ)(γ:Curve Ipar ℂ) where
  g:ℝ→ℂ
  gd:DifferentiableOn ℝ g Ipar
  gm:MapsTo g Ipar (S A.h)
  simple:InjOn (A.P∘g) Ipar
  sub:Subcurve γ (smoothCurve (A.P∘g) (A.chart.af.diff.continuousOn.comp gd.continuousOn gm))
  arc:PhysicalCrossingWitness A B b u v g

theorem actual_oriented_mixed_side {U K T:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hT:IsCompact T)
    (A:RingCoordinates U K)(B:RingCoordinates U T)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Ji:InjOn J (S B.h))(Je:∀z∈S B.h,A.P (J z)=B.P z)
    (JImage:J '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    (hTop:∀r∈Ioo 0 A.h,∃ δ > 0, ∀ z ∈ S B.h, B.h - δ < z.im → r < (J z).im)
    {u v:ℝ}(huv:u<v){b:ℝ→ℝ}(bMono:StrictMonoOn b (Ioo u v))
    (bLim:∀x∈Ioo u v,Tendsto J (𝓝[S B.h] (b x:ℂ)) (𝓝 (x:ℂ)))
    (hFree:∀x∈Ioo u v,RA.axisPhase x∉closure (A.theta '' (T\K)))
    (hRegions:∀z∈T\K,∃ D:PhysicalAttachment T K (U\K),z∈D.B)
    {g Γ:ℝ→ℂ}(gc:Continuous g)(gd:DifferentiableOn ℝ g Ipar)
    (gm:MapsTo g Ipar (S A.h))(gi:InjOn (A.P∘g) Ipar)
    (Γc:Continuous Γ)(hΓ:∀t∈Ipar,Γ t=A.P (g t))(hΓ0:Γ 0∈T)(hΓ1:Γ 1∈T)
    {x y:ℝ}(hx:MixedContactLabel (T:=T) A RA x (g 0))(hy:MixedContactLabel (T:=T) A RA y (g 1))
    (hSide:(x≤u∧v≤y)∨(y≤u∧v≤x)):
    Nonempty (OrientedMixedSideWitness A B b u v (smoothCurve (A.P∘g)
      (A.chart.af.diff.continuousOn.comp gd.continuousOn gm))):=by
  let γ:=smoothCurve (A.P∘g) (A.chart.af.diff.continuousOn.comp gd.continuousOn gm)
  have forward {w Ξ:ℝ→ℂ}(wc:Continuous w)(wd:DifferentiableOn ℝ w Ipar)
      (wm:MapsTo w Ipar (S A.h))(wi:InjOn (A.P∘w) Ipar)
      (Ξc:Continuous Ξ)(he:∀t∈Ipar,Ξ t=A.P (w t))(hΞ0:Ξ 0∈T)(hΞ1:Ξ 1∈T)
      {a c:ℝ}(ha:MixedContactLabel (T:=T) A RA a (w 0))(hc:MixedContactLabel (T:=T) A RA c (w 1))
      (haL:a≤u)(hcR:v≤c)
      (hSub:Subcurve γ (smoothCurve (A.P∘w) (A.chart.af.diff.continuousOn.comp wd.continuousOn wm))):
      Nonempty (OrientedMixedSideWitness A B b u v γ):=by
    obtain ⟨G⟩:=actual_DL5_mixed_physical_crossing hU hK hT A B RA RB Jd Jm Ji Je JImage hTop
      huv bMono bLim hFree hRegions wc.continuousOn wd wm Ξc he hΞ0 hΞ1 haL hcR
      (actual_mixed_contact_left A RA ha haL) (actual_mixed_contact_right A RA hc hcR)
    exact ⟨⟨w,wd,wm,wi,hSub,G⟩⟩
  rcases hSide with h|h
  · exact forward gc gd gm gi Γc hΓ hΓ0 hΓ1 hx hy h.1 h.2 (actual_subcurve_refl γ)
  let l:ℝ→ℝ:=fun t=>1-t
  have lc:Continuous l:=continuous_const.sub continuous_id
  have ld:Differentiable ℝ l:=by dsimp [l];fun_prop
  have lm:MapsTo l Ipar Ipar:=fun t ht=>⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  let w:=g∘l
  let Ξ:=Γ∘l
  have wd:DifferentiableOn ℝ w Ipar:=gd.comp ld.differentiableOn lm
  have wm:MapsTo w Ipar (S A.h):=gm.comp lm
  have wi:InjOn (A.P∘w) Ipar:=by
    intro s hs t ht he
    have he':l s=l t:=gi (lm hs) (lm ht) he
    dsimp [l] at he'
    linarith
  have hSub:Subcurve γ (smoothCurve (A.P∘w) (A.chart.af.diff.continuousOn.comp wd.continuousOn wm)):=by
    have hG:DifferentiableOn ℝ (A.P∘g) Ipar:=(A.chart.af.diff.restrictScalars ℝ).comp gd gm
    have hW:DifferentiableOn ℝ (fun t:ℝ=>(A.P∘g) (1-t)) Ipar:=hG.comp ld.differentiableOn lm
    exact actual_reverse_smooth_subcurve hG hW
  exact forward (gc.comp lc) wd wm wi (Γc.comp lc) (fun t ht=>hΓ _ (lm ht))
    (by simpa [Ξ,l] using hΓ1) (by simpa [Ξ,l] using hΓ0)
    (by simpa [w,l] using hy) (by simpa [w,l] using hx) h.1 h.2 hSub

end GeneralMultibrot.ActualDLRealAttachment
