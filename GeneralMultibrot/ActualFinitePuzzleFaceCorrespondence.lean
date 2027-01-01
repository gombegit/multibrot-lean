/-
Actual components of genuine finite rational ray graphs have invariant
sample-phase identifications throughout finite-cut indistinguishability.
The labels are actual angular gap samples, not combinatorial faces.
-/
module
public import GeneralMultibrot.ActualFinitePuzzleSampleCompleteness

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
namespace GeneralMultibrot.ActualFinitePuzzleFaceCorrespondence
set_option maxHeartbeats 4200000

/-- Two true angular samples belong to the same actual finite graph
complement component simultaneously for finite-cut equivalent all-
repelling infinite-orbit parameters. -/
theorem actual_puzzle_samples_position_of_indistinguishable {d m n k:ℕ} (hd:2≤d) (hn:0<n)
    {u:Fin k→ℂ} (hu:∀i,u i∈eventualPhaseSet d m n) (hInj:Injective u)
    {s t:ℂ} (hs:‖s‖=1) (ht:‖t‖=1) (hSu:∀i,s≠u i) (hTu:∀i,t≠u i)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b):
    rayPt (fun p=>globalChi d hd p.1 p.2) a t (1/2)∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s a ↔
      rayPt (fun p=>globalChi d hd p.1 p.2) b t (1/2)∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s b:=by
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
  let g:V→ℂ:=fun c=>rayPt (fun p=>globalChi d hd p.1 p.2) c.val t (T c.val/2)
  have hf:Continuous f:=by
    let J:V→(ℂ × ℂ):=fun c=>(c.val,(Real.exp (T c.val/2):ℂ)*s)
    have hJ:Continuous J:=(continuous_subtype_val.comp continuous_subtype_val).prodMk
      ((continuous_ofReal.comp (Real.continuous_exp.comp ((hTC.comp continuous_subtype_val).div_const _))).mul continuous_const)
    exact (globalChart d hd).chi_cont.comp_continuous hJ (fun c=>target_any hs (hHalf c.val))
  have hg:Continuous g:=by
    let J:V→(ℂ × ℂ):=fun c=>(c.val,(Real.exp (T c.val/2):ℂ)*t)
    have hJ:Continuous J:=(continuous_subtype_val.comp continuous_subtype_val).prodMk
      ((continuous_ofReal.comp (Real.continuous_exp.comp ((hTC.comp continuous_subtype_val).div_const _))).mul continuous_const)
    exact (globalChart d hd).chi_cont.comp_continuous hJ (fun c=>target_any ht (hHalf c.val))
  have hfA:∀c x,G (c,x)≠f c:=fun c x=>movingPuzzleGraph_avoids_high_sample hd hTH hHalf hu P hs hSu c.val x
  have hgA:∀c x,G (c,x)≠g c:=fun c x=>movingPuzzleGraph_avoids_high_sample hd hTH hHalf hu P ht hTu c.val x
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
  have haG:g aa=rayPt (fun p=>globalChi d hd p.1 p.2) a t (1/2):=by simp only [g,hOne aa.val ha.1];rfl
  have hbG:g bb=rayPt (fun p=>globalChi d hd p.1 p.2) b t (1/2):=by simp only [g,hOne bb.val hb.1];rfl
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


end GeneralMultibrot.ActualFinitePuzzleFaceCorrespondence
