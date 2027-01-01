/- Actual selected literal proper time-gap -> genuine full
coordinate -> SAME original analytic sheet -> unit physical
metric. Excluding the exact original corner mask ensures both
true ideal coordinates central, rather than assuming a new
smooth path. This is the analytic input for the actual primary
S3/S4 and first-departure other-star tests. Source-only. -/
module
public import GeneralMultibrot.ActualALOrientedPhysicalCornerMass
public import GeneralMultibrot.ActualALCanonicalPairOrientation
public import GeneralMultibrot.ActualALPrescribedMetricStarRegistry
public import GeneralMultibrot.CanonicalActualMarkedSmoothCoordinate
public import GeneralMultibrot.CanonicalActualALClassType
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory unitInterval
open scoped Classical ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.CanonicalActualCompleteLiftSegment
open GeneralMultibrot.CanonicalActualMarkedSmoothCoordinate GeneralMultibrot.CanonicalActualALClassType
open GeneralMultibrot.ActualALLiteralDepthMetricTests
open GeneralMultibrot.ActualALWideSheetAtlas GeneralMultibrot.ActualALPhysicalCornerMass
open GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
namespace GeneralMultibrot.ActualALNoncornerOrientedSheetGain
set_option autoImplicit false
set_option maxHeartbeats 2100000
local notation "Ipar"=>Ioo (0:ℝ) 1

variable {p m e:ℕ}{Y X U:Set ℂ}{N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable {H:Sys Y N P h}(a:Fin m→Arc P h)(D:MeasuredCanonicalFamily H a)
variable (M:∀i,FullMarkedFlower H (a i))(Wset:Finset (Fin m))
variable {ι F:ℂ→ℂ}(Fd:DifferentiableOn ℂ F X)
variable (Lift:∀k,MarkedInitialLift (D.X k) (D.q k) ι U)
variable {Star:Type}(G:Set (Fin m×ℝ))(C:LiteralGaps (Star:=Star) Lift G)
variable (B:WideSheetFamily (X:=X) (F:=F) (e:=e) a M Wset)

section
variable {a}

def literalPiece (ell:Fin m×ℝ)(st:ℝ×ℝ):ℝ→ℂ:=
  fun r=>actualLiftedLeaf Lift ell (st.1+r*(st.2-st.1))

end

include Fd in
theorem actual_noncorner_oriented_literal_sheet_gain
    (ell:Fin m×ℝ)(he:ell∈G)(hGood:ell∉cornerBadOriented (X:=X) (F:=F) a D M Wset Lift G C)
    (st:ℝ×ℝ)(hst:st∈C.gaps ell)(i:Wset)(rev:Bool)
    (gm:MapsTo (orientedLiteralGap D Lift ell st rev) Ipar X)
    (α:ProperIdealPath (h (a i.val).e) 0 (h (a i.val).e) univ (a i.val).J)
    (hPhys:∀t∈Ioo (0:I) 1,P (a i.val).e (α.path t)=F (orientedLiteralGap D Lift ell st rev (t:ℝ))):
    ∃(u:ℝ→ℂ)(ud:DifferentiableOn ℝ u Ipar)(gd:DifferentiableOn ℝ (literalPiece D Lift ell st) Ipar),
      MapsTo u Ipar (Bx (M i.val).M.R.W)∧
      (∀t∈Ipar,F (orientedLiteralGap D Lift ell st rev t)=ActualALWideSheetAtlas.k a M Wset i (u t))∧
      ∃x y:ℝ,x∈Icc 2 ((M i.val).M.R.W-2)∧y∈Ioo 0 (M i.val).M.R.W∧
        Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ))∧Tendsto u (𝓝[<] (1:ℝ)) (𝓝 ((y:ℂ)+Complex.I))∧
        ∃l:Fin e,(∀t∈Ipar,orientedLiteralGap D Lift ell st rev t=B.L i l (u t))∧
          1≤length (smoothCurve (literalPiece D Lift ell st) gd.continuousOn) (B.ρ i l):=by
  classical
  let g:=orientedLiteralGap D Lift ell st rev
  obtain ⟨hs,hst',ht⟩:=C.bounds ell he st hst
  have hTm:MapsTo (fun t:ℝ=>st.1+t*(st.2-st.1)) Ipar Ipar:=by
    intro t ht'
    have hd:0<st.2-st.1:=sub_pos.mpr hst'
    exact ⟨by nlinarith[mul_pos ht'.1 hd],by nlinarith[mul_pos (sub_pos.mpr ht'.2) hd]⟩
  have gd0:DifferentiableOn ℝ (literalPiece D Lift ell st) Ipar:=
    (actual_lifted_leaf_differentiable Lift (C.complete ell he)).comp (by fun_prop) hTm
  have htmap:=actual_oriented_gap_time_maps hs hst' ht rev
  have gtd:Differentiable ℝ (orientedGapTime st rev):=by unfold orientedGapTime;fun_prop
  have gd:DifferentiableOn ℝ g Ipar:=
    (actual_lifted_leaf_differentiable Lift (C.complete ell he)).comp gtd.differentiableOn htmap
  have hFd:DifferentiableOn ℝ (F∘g) Ipar:=(Fd.restrictScalars ℝ).comp gd gm
  let ζ:ℝ→ℂ:=(actualProperPath α).extend
  have ζc:ContinuousOn ζ Ipar:=(actualProperPath α).continuous_extend.continuousOn
  have ζm:MapsTo ζ Ipar (S (h (a i.val).e)):=by
    intro t ht'
    change (actualProperPath α).extend t∈S (h (a i.val).e)
    rw[Path.extend_apply _ ⟨ht'.1.le,ht'.2.le⟩]
    exact α.interior _ ht'
  have hProj:∀t∈Ipar,P (a i.val).e (ζ t)=(F∘g) t:=by
    intro t ht'
    change P (a i.val).e ((actualProperPath α).extend t)=F (g t)
    rw[Path.extend_apply _ ⟨ht'.1.le,ht'.2.le⟩]
    exact hPhys _ ht'
  obtain ⟨_,_,_,_,Cfar⟩:=H.cf (a i.val).L (a i.val).N
  obtain ⟨y',hy'⟩:=Cfar.lim_up (a i.val).L.m α.finish.1
  have hRep:α.path 1=((α.path 1).re:ℂ)+(h (a i.val).e)*Complex.I:=by apply Complex.ext <;> simp[α.finish.2]
  rw[←hRep] at hy'
  have hyFar:Tendsto ((a i.val).T∘ζ) (𝓝[<] (1:ℝ)) (𝓝[S (h (a i.val).f)] (y':ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨hy'.comp (actual_AL_terminal_strip_limit α),?_⟩
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht'
    exact (a i.val).L.m (ζm ht')
  obtain ⟨u,ud,um,hu,hu0,hu1⟩:=actual_marked_smooth_full_coordinate H (a i.val) (M i.val).M
    hFd ζc ζm hProj (actual_proper_lower_start_limit α) hyFar
  let x:ℝ:=(M i.val).M.lower (α.path 0).re
  let y:ℝ:=(M i.val).M.upper y'
  have hRel:∀t∈Ipar,F (g t)=ActualALWideSheetAtlas.k a M Wset i (u t):=fun t ht'=>(hu t ht').symm
  have hNo:∀right:Bool,¬corner (M i.val).M.R.W right x y:=by
    intro right hc
    apply hGood
    exact ⟨he,st,hst,rev,i,right,u,ud,um,gm,hRel,x,y,hu0,hu1,hc⟩
  have hL:¬(x≤2∨y≤2):=hNo false
  have hR:¬((M i.val).M.R.W-2≤x∨(M i.val).M.R.W-2≤y):=hNo true
  have hx:x∈Icc 2 ((M i.val).M.R.W-2):=
    ⟨(lt_of_not_ge (fun h=>hL (Or.inl h))).le,(lt_of_not_ge (fun h=>hR (Or.inl h))).le⟩
  have hy:y∈Ioo 0 (M i.val).M.R.W:=by
    have ha:2<y:=lt_of_not_ge (fun h=>hL (Or.inr h))
    have hb:y<(M i.val).M.R.W-2:=lt_of_not_ge (fun h=>hR (Or.inr h))
    exact ⟨by linarith,by linarith⟩
  obtain ⟨l,hPath,hLen⟩:=B.gain i ud gd um gm hRel hx hu0 hu1
  obtain ⟨rd,hLen'⟩:=actual_AL_oriented_smooth_length_le rev gd0 (B.ρ i l) (B.metricMeas i l)
  have hEq:EqOn g ((literalPiece D Lift ell st)∘actualALOrientReal rev) Ipar:=by
    intro t ht
    change actualLiftedLeaf Lift ell (orientedGapTime st rev t)=_
    rw [actual_oriented_gap_time]
    rfl
  have hCompare:length (smoothCurve g gd.continuousOn) (B.ρ i l)≤
      length (smoothCurve (literalPiece D Lift ell st) gd0.continuousOn) (B.ρ i l):=by
    rw [smoothCurve_eqOn hEq]
    exact hLen'
  exact ⟨u,ud,gd0,um,hRel,x,y,hx,hy,hu0,hu1,l,hPath,hLen.trans hCompare⟩

end GeneralMultibrot.ActualALNoncornerOrientedSheetGain
