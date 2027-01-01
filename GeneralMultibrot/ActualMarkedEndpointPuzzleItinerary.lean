/-
A further genuine periodically or preperiodically landed endpoint
not lying on the selected graph has actual puzzle-piece incidence
invariant throughout finite-cut indistinguishability. This is needed
for repeated straightened satellite dividing-mark transfers.
-/
module
public import GeneralMultibrot.ActualFinitePuzzleFaceCorrespondence

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped unitInterval
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.RepellingRayGraph
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualEventualLandingMotion
open GeneralMultibrot.ActualEventualMarkedProfiles GeneralMultibrot.ActualEventualProfileIncidence
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualFiniteCutCriticalItinerary GeneralMultibrot.ActualFinitePuzzleSampleCompleteness
open GeneralMultibrot.ActualFiniteCutPeriodicLamination
namespace GeneralMultibrot.ActualMarkedEndpointPuzzleItinerary
set_option maxHeartbeats 4200000

theorem actual_marked_endpoint_piece_position_of_indistinguishable {d m n k:ℕ} (hd:2≤d) (hn:0<n)
    {u:Fin k→ℂ} (hu:∀i,u i∈eventualPhaseSet d m n) (hInj:Injective u)
    {s v:ℂ} (hs:‖s‖=1) (hv:v∈eventualPhaseSet d m n) (hSu:∀i,s≠u i)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b)
    (hAvoid:∀i,¬ActualColand d hd a (u i) v):
    landingPoint (fun p=>globalChi d hd p.1 p.2) a v∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s a ↔
      landingPoint (fun p=>globalChi d hd p.1 p.2) b v∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s b:=by
  classical
  let B:=m+n
  let F:=eventualForbidden d hd B n
  let U:=motionDomain d hd B n
  let T:U→ℝ:=fun c=>1+2*greenPotential d c 0
  have hTC:Continuous T:=by
    exact continuous_const.add (continuous_const.mul ((continuous_parameterPotential d hd).comp continuous_subtype_val))
  have hTH(c:U):greenPotential d c 0<T c:=by
    have hg:=greenPotential_nonneg d hd c 0
    dsimp [T];linarith
  have hHalf(c:U):greenPotential d c 0<T c/2:=by dsimp [T];linarith
  have hOne(c:U)(hc:(c:ℂ)∈multibrotSet d):T c=1:=by simp [T,greenPotential_zero_of_mem hd hc]
  let P:∀i:Fin k,MarkedProfile d m n B hd (u i) T:=fun i=>
    Classical.choice (actual_marked_eventual_profile hd hn (by dsimp [B];omega) (hu i) hTC hTH)
  let Q:MarkedProfile d m n B hd v T:=Classical.choice (actual_marked_eventual_profile hd hn (by dsimp [B];omega) hv hTC hTH)
  let W:=connectedComponentIn Fᶜ a
  have haU:a∈U:=eventualForbidden_avoids_repelling hd hn ha
  have hbU:b∈U:=eventualForbidden_avoids_repelling hd hn hb
  have haW:a∈W:=mem_connectedComponentIn haU
  have hbW:b∈W:=hCut F (eventualForbidden_closed hd hn) (eventualForbidden_finite_on_M hd hn) haU hbU
  have hWU:W⊆U:=connectedComponentIn_subset _ _
  let V:Set U:=Subtype.val ⁻¹' W
  have hV:IsPreconnected V:=by
    rw [←Topology.IsInducing.subtypeVal.isPreconnected_image,Subtype.image_preimage_coe,inter_eq_right.mpr hWU]
    exact isPreconnected_connectedComponentIn
  letI:PreconnectedSpace V:=Subtype.preconnectedSpace hV
  let aa:V:=⟨⟨a,haU⟩,haW⟩
  let bb:V:=⟨⟨b,hbU⟩,hbW⟩
  let G:V × RayGraphIndex k→ℂ:=fun p=>movingPuzzleGraph hd P (p.1.val,p.2)
  have hG:Continuous G:=(movingPuzzleGraph_continuous hd hTC hTH P).comp (by fun_prop)
  have hRel'(c c':V)(x y:RayGraphIndex k)(he:G (c,x)=G (c,y)):G (c',x)=G (c',y):=
    movingPuzzleGraph_identifications hd hn (by dsimp [B];omega) hTH hu hInj P hV c.2 c'.2 he
  let f:V→ℂ:=fun c=>rayPt (fun p=>globalChi d hd p.1 p.2) c.val s (T c.val/2)
  let g:V→ℂ:=fun c=>Q.X (1,c.val)
  have hf:Continuous f:=by
    let J:V→(ℂ × ℂ):=fun c=>(c.val,(Real.exp (T c.val/2):ℂ)*s)
    have hJ:Continuous J:=(continuous_subtype_val.comp continuous_subtype_val).prodMk
      ((continuous_ofReal.comp (Real.continuous_exp.comp ((hTC.comp continuous_subtype_val).div_const _))).mul continuous_const)
    exact (globalChart d hd).chi_cont.comp_continuous hJ (fun c=>target_any hs (hHalf c.val))
  have hg:Continuous g:=(markedEndpoint_continuous hd Q).comp continuous_subtype_val
  have hfA:∀c x,G (c,x)≠f c:=fun c x=>movingPuzzleGraph_avoids_high_sample hd hTH hHalf hu P hs hSu c.val x
  have hgA:∀c x,G (c,x)≠g c:=by
    intro c x he
    have hT:0<T c.val:=(greenPotential_nonneg d hd c.val 0).trans_lt (hTH c.val)
    have hg0:greenPotential d c.val (g c)=0:=by
      simpa [g] using Q.green (1,c.val) ⟨by simp,mem_univ _⟩
    have hHt:=movingPuzzleGraph_green hd hTH P c.val x
    change greenPotential d c.val (G (c,x))=T c.val*labelHeight x at hHt
    rw [he,hg0] at hHt
    have hx0:labelHeight x=0:=(mul_eq_zero.mp hHt.symm).resolve_left hT.ne'
    cases x with
    | inl w=>norm_num [labelHeight] at hx0
    | inr k=>
      change (k.2:ℝ)=0 at hx0
      change (P k.1).X (1-(k.2:ℝ),c.val)=Q.X (1,c.val) at he
      rw [hx0,sub_zero] at he
      have hMove:=(actual_eventual_colanding_invariant_on_preconnected_domain
        (markedEndpoint_continuous hd (P k.1)) (markedEndpoint_continuous hd Q)
        (P k.1).endpoint Q.endpoint hV c.2 aa.2).1 he
      exact hAvoid k.1 ⟨g aa,by simpa [g,hMove] using (P k.1).lands aa.val ha.1,
        Q.lands aa.val ha.1⟩
  have hPiece(c:V)(hc:(c.val:ℂ)∈multibrotSet d):
      canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s (c.val:ℂ)=
      connectedComponentIn (range fun x=>G (c,x))ᶜ (f c):=by
    have he:=movingPuzzleGraph_eq_canonical hd P c.val hc (hOne c.val hc)
    unfold canonicalPiece canonicalGraph
    rw [←he]
    change connectedComponentIn (range fun x=>movingPuzzleGraph hd P (c.val,x))ᶜ
      (rayPt _ (c.val:ℂ) s (1/2))=connectedComponentIn (range fun x=>movingPuzzleGraph hd P (c.val,x))ᶜ (f c)
    simp only [f,hOne c.val hc]
  rw [show canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s a=
      canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s (aa.val:ℂ) from rfl,
    hPiece aa ha.1,
    show canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s b=
      canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s (bb.val:ℂ) from rfl,
    hPiece bb hb.1]
  have haG:g aa=landingPoint (fun p=>globalChi d hd p.1 p.2) a v:=(landingPoint_eq (Q.lands aa.val ha.1)).symm
  have hbG:g bb=landingPoint (fun p=>globalChi d hd p.1 p.2) b v:=(landingPoint_eq (Q.lands bb.val hb.1)).symm
  rw [←haG,←hbG]
  change g aa∈connectedComponentIn (range fun x=>G (aa,x))ᶜ (f aa) ↔
    g bb∈connectedComponentIn (range fun x=>G (bb,x))ᶜ (f bb)
  constructor
  · intro h
    by_contra hn
    exact MovingGraphSeparation.separated_const hG hRel' hf hg hfA hgA (s₀:=bb) hn aa h
  · intro h
    by_contra hn
    exact MovingGraphSeparation.separated_const hG hRel' hf hg hfA hgA (s₀:=aa) hn bb h


end GeneralMultibrot.ActualMarkedEndpointPuzzleItinerary
