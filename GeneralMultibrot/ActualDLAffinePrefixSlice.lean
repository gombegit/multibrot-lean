/-
The physical fat/ thin Step1/2 prefix is restricted to its literal
affine segment joining actual hit times. This handles either order
of hits and supplies the exact smoothCurve subcurve relation.
-/
module
public import GeneralMultibrot.ActualDLStandardPhysicalSector
public import GeneralMultibrot.ActualDLSubcurveChain

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLAttachmentSectorMarks
open GeneralMultibrot.ActualDLMaximalPruning
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- True smooth affine slice even in reversed physical orientation. -/
theorem actual_affine_prefix_path {g:ℝ→ℂ}(gc:Continuous g)(gd:DifferentiableOn ℝ g Ipar)
    (gi:InjOn g Ipar){u v:ℝ}(hu:u∈Icc 0 1)(hv:v∈Icc 0 1)(hne:u≠v):
    ∃(β:Path (g u) (g v))(βd:DifferentiableOn ℝ β.extend Ipar),
      InjOn β.extend Ipar∧
      Subcurve (smoothCurve g gd.continuousOn) (smoothCurve β.extend βd.continuousOn)∧
      (∀t∈Ipar,u+t*(v-u)∈Ioo (min u v) (max u v))∧
      ∀t∈Ipar,β.extend t=g (u+t*(v-u)):=by
  let l:ℝ→ℝ:=fun t=>u+t*(v-u)
  have lc:Continuous l:=by dsimp [l];fun_prop
  have lm:MapsTo l Ipar (Ioo (min u v) (max u v)):=by
    intro t ht
    rcases lt_or_gt_of_ne hne with h|h
    · rw [min_eq_left h.le,max_eq_right h.le]
      change u<u+t*(v-u)∧u+t*(v-u)<v
      exact ⟨lt_add_of_pos_right _ (mul_pos ht.1 (sub_pos.mpr h)),by
        have h':=mul_lt_of_lt_one_left (sub_pos.mpr h) ht.2
        linarith⟩
    · rw [min_eq_right h.le,max_eq_left h.le]
      change v<u+t*(v-u)∧u+t*(v-u)<u
      exact ⟨by have h':=mul_lt_of_lt_one_left (sub_pos.mpr h) ht.2; linarith,
        by have h':=mul_neg_of_pos_of_neg ht.1 (sub_neg.mpr h);linarith⟩
  have lm':MapsTo l Ipar Ipar:=fun t ht=>⟨(le_min hu.1 hv.1).trans_lt (lm ht).1,(lm ht).2.trans_le (max_le hu.2 hv.2)⟩
  obtain ⟨ld,hSub⟩:=GeneralMultibrot.ActualAffineSmoothSubcurve.actual_affine_smooth_subcurve
    gd (sub_ne_zero.mpr hne.symm) lm'
  let β:Path (g u) (g v):=⟨⟨fun t=>g (l t),(gc.comp lc).comp continuous_subtype_val⟩,
    by simp [l],by simp [l]⟩
  have hEq:EqOn β.extend (g∘l) Ipar:=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    rfl
  have βd:DifferentiableOn ℝ β.extend Ipar:=ld.congr hEq
  have βi:InjOn β.extend Ipar:=by
    intro s hs t ht he
    have he':l s=l t:=gi (lm' hs) (lm' ht) ((hEq hs).symm.trans (he.trans (hEq ht)))
    dsimp [l] at he'
    have hProd:s*(v-u)=t*(v-u):=add_left_cancel he'
    exact mul_right_cancel₀ (sub_ne_zero.mpr hne.symm) hProd
  have hC:smoothCurve β.extend βd.continuousOn=smoothCurve (g∘l) ld.continuousOn:=
    smoothCurve_eqOn hEq
  exact ⟨β,βd,βi,hC.symm ▸ hSub,lm,hEq⟩

/-- Genuine standard-side extraction directly from arbitrary two
actual prefix hit times lying in distinct physical attachment
sectors. The source prefix's original measure is retained. -/
theorem actual_standard_side_from_prefix_hits
    {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d){U K T:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hT:IsCompact T)(hTU:T⊆U)(hKT:K⊆T)
    (hTG:T⊆filledJuliaSet d c)
    (A:RingCoordinates U K)(B:RingCoordinates U T)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Ji:InjOn J (S B.h))(Je:∀z∈S B.h,A.P (J z)=B.P z)
    (JImage:J '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    (hTop:∀r∈Ioo 0 A.h,∃ δ > 0,∀z∈S B.h,B.h - δ < z.im → r < (J z).im)
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {C:Set ℂ}{m:ℕ}(r:ℕ→ℝ)(hlt:∀i<m,r i<r (i+1))(hper:r m=r 0+1)
    (hCover:∀x:ℝ,RA.axisPhase x∈C↔∃i:Fin m,∃n:ℤ,x=r i+n)
    (hC:∀q∈closure (A.theta '' (T\K)),‖q‖=1→q∈C)
    (L R:RaySector hd c)(hL:L.x∈K)(hR:R.x∈K)(hne:L.x≠R.x)
    (hDL:Disjoint K L.reg)(hDR:Disjoint K R.reg)
    (hCL:closure L.reg∩K={L.x})(hCR:closure R.reg∩K={R.x})
    {g:ℝ→ℂ}(gc:Continuous g)(gd:DifferentiableOn ℝ g Ipar)
    (gm:MapsTo g Ipar U)(gi:InjOn g Ipar){u v:ℝ}(hu:u∈Icc 0 1)(hv:v∈Icc 0 1)(huv:u≠v)
    (hp:g u∈T)(hq:g v∈T)(hpL:g u∈L.reg)(hqR:g v∈R.reg)
    (hAvoid:∀t∈Ioo (min u v) (max u v),g t∉K):
    Nonempty (StandardSideWitness A B RA J (m:=m) r (smoothCurve g gd.continuousOn)):=by
  obtain ⟨β,βd,βi,hSub,hl,hEq⟩:=actual_affine_prefix_path gc gd gi hu hv huv
  have hβ:∀t∈Ioo (0:I) 1,β t∈U\K:=by
    intro t ht
    have ht':(t:ℝ)∈Ipar:=ht
    have he:β t=g (u+(t:ℝ)*(v-u)):=by
      rw [←hEq _ ht',Path.extend_apply _ t.2]
    rw [he]
    have hlt:=hl _ ht'
    exact ⟨gm ⟨(le_min hu.1 hv.1).trans_lt hlt.1,hlt.2.trans_le (max_le hu.2 hv.2)⟩,hAvoid _ hlt⟩
  obtain ⟨W⟩:=actual_standard_side_from_physical_sectors hc hU hK hT hTU hKT hTG A B RA RB
    Jd Jm Ji Je JImage hTop hRegions r hlt hper hCover hC L R hL hR hne hDL hDR hCL hCR
    β hp hq hpL hqR βd βi hβ
  exact ⟨⟨W.g,W.gd,W.gm,W.gSimple,actual_subcurve_chain hSub W.gSub,
    W.i,W.n,W.b,W.mono,W.back,W.free,W.arc⟩⟩

end GeneralMultibrot.ActualDLRealAttachment
