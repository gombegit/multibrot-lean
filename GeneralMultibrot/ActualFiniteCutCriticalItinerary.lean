/-
Actual critical-orbit puzzle itineraries for the genuine finite-cut
indistinguishable repelling pair. Every finite rational ray graph is
moved over the connected complement of a finite physical forbidden
cut with enlarged angular horizon. The graph's exact Green heights,
positive label incidence, regular endpoint incidence and critical
point exclusions are all genuine polynomial statements.
-/
module
public import GeneralMultibrot.ActualEventualProfileIncidence
public import GeneralMultibrot.ActualFiniteCutRationalLamination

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
namespace GeneralMultibrot.ActualFiniteCutCriticalItinerary
set_option maxHeartbeats 4200000

/-- True moving compact graph, with one equipotential (all its
directions) and finitely many fully marked actual ray segments. -/
def movingPuzzleGraph {d m n B k:ℕ} (hd:2≤d)
    {T:motionDomain d hd B n→ℝ} {u:Fin k→ℂ}
    (P:∀i:Fin k,MarkedProfile d m n B hd (u i) T)
    (p:motionDomain d hd B n × RayGraphIndex k):ℂ:=
  match p.2 with
  | Sum.inl w=>rayPt (fun q=>globalChi d hd q.1 q.2) p.1 w (T p.1)
  | Sum.inr a=>(P a.1).X (1-(a.2:ℝ),p.1)

theorem movingPuzzleGraph_continuous {d m n B k:ℕ} (hd:2≤d)
    {T:motionDomain d hd B n→ℝ} {u:Fin k→ℂ}
    (hTC:Continuous T)
    (hTH:∀c:motionDomain d hd B n,greenPotential d c 0<T c)
    (P:∀i:Fin k,MarkedProfile d m n B hd (u i) T):
    Continuous (movingPuzzleGraph hd P):=by
  let U:=motionDomain d hd B n
  let C:=globalChart d hd
  let χ:=fun q : ℂ × ℂ=>globalChi d hd q.1 q.2
  let A:=sphere (0:ℂ) 1
  have hEquip:Continuous (fun p:U×A=>rayPt χ p.1 p.2 (T p.1)):=by
    let F:U×A→(ℂ × ℂ):=fun p=>(p.1,(Real.exp (T p.1):ℂ)*(p.2:ℂ))
    have hF:Continuous F:=(continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_ofReal.comp (Real.continuous_exp.comp (hTC.comp continuous_fst))).mul (continuous_subtype_val.comp continuous_snd))
    exact C.chi_cont.comp_continuous hF
      (fun p=>target_any (show ‖(p.2:ℂ)‖=1 by simpa [A,Metric.mem_sphere,dist_eq_norm] using p.2.2) (hTH p.1))
  have hArc₀:Continuous (fun p:Fin k × (U×unitInterval)=>(P p.1).X (1-(p.2.2:ℝ),p.2.1)):=
    continuous_prod_of_discrete_left.mpr fun i=>
      (P i).cont.comp_continuous (by fun_prop) (fun p=>⟨⟨by linarith [p.2.2.2],by linarith [p.2.2.1]⟩,mem_univ _⟩)
  have hReorder:Continuous (fun p:U × (Fin k × unitInterval)=>(p.2.1,(p.1,p.2.2))):=by fun_prop
  have hArc:=hArc₀.comp hReorder
  have hSum:Continuous (Sum.elim (fun p:U×A=>rayPt χ p.1 p.2 (T p.1))
    (fun p:U × (Fin k×unitInterval)=>(P p.2.1).X (1-(p.2.2:ℝ),p.1))):=
    continuous_sumElim.2 ⟨hEquip,hArc⟩
  let H:(U × (A ⊕ (Fin k×unitInterval))) ≃ₜ ((U×A) ⊕ (U×(Fin k×unitInterval))):=Homeomorph.prodSumDistrib
  have hcomp:=hSum.comp H.continuous
  convert hcomp using 1
  funext p
  obtain ⟨c,x⟩:=p
  cases x <;> rfl

theorem movingPuzzleGraph_green {d m n B k:ℕ} (hd:2≤d)
    {T:motionDomain d hd B n→ℝ} {u:Fin k→ℂ}
    (hTH:∀c:motionDomain d hd B n,greenPotential d c 0<T c)
    (P:∀i:Fin k,MarkedProfile d m n B hd (u i) T)
    (c:motionDomain d hd B n) (x:RayGraphIndex k):
    greenPotential d c (movingPuzzleGraph hd P (c,x))=T c*labelHeight x:=by
  cases x with
  | inl w=>
    change greenPotential d c (rayPt (fun q=>globalChi d hd q.1 q.2) c (w:ℂ) (T c))=T c*1
    simpa only [mul_one] using ray_green_any (globalChart d hd) (show ‖(w:ℂ)‖=1 by simpa using w.2) (hTH c)
  | inr a=>
    change greenPotential d c ((P a.1).X (1-(a.2:ℝ),c))=T c*(a.2:ℝ)
    have h:1-(a.2:ℝ)∈Icc (0:ℝ) 1:=⟨by linarith [a.2.2.2],by linarith [a.2.2.1]⟩
    have he:=(P a.1).green (1-(a.2:ℝ),c) ⟨h,mem_univ _⟩
    simpa only [sub_sub_cancel] using he

theorem movingPuzzleGraph_high {d m n B k:ℕ} (hd:2≤d)
    {T:motionDomain d hd B n→ℝ} {u:Fin k→ℂ}
    (P:∀i:Fin k,MarkedProfile d m n B hd (u i) T)
    (c:motionDomain d hd B n) (x:RayGraphIndex k)
    (h:greenPotential d c 0<T c*labelHeight x):
    movingPuzzleGraph hd P (c,x)=rayPt (fun q=>globalChi d hd q.1 q.2)
      c (labelPhase u x) (T c*labelHeight x):=by
  cases x with
  | inl w=>simp [movingPuzzleGraph,labelPhase,labelHeight]
  | inr a=>
    change greenPotential d c 0<T c*(a.2:ℝ) at h
    change (P a.1).X (1-(a.2:ℝ),c)=rayPt _ c (u a.1) (T c*(a.2:ℝ))
    have hp:1-(a.2:ℝ)∈Icc (0:ℝ) 1:=⟨by linarith [a.2.2.2],by linarith [a.2.2.1]⟩
    have he:=(P a.1).high (1-(a.2:ℝ),c) ⟨hp,mem_univ _⟩ (by simpa only [sub_sub_cancel] using h)
    simpa only [sub_sub_cancel] using he

theorem markedEndpoint_continuous {d m n B:ℕ} (hd:2≤d)
    {T:motionDomain d hd B n→ℝ} {u:ℂ} (P:MarkedProfile d m n B hd u T):
    Continuous (fun c=>P.X (1,c)) :=
  P.cont.comp_continuous (by fun_prop) (fun c=>⟨by simp,mem_univ _⟩)

/-- Complete graph-label identifications are constant on a
preconnected subset of the actual enlarged forbidden domain.
Positive-height labels are exact physical phase incidences; zero
labels are genuinely regular preperiodic endpoint coincidences. -/
theorem movingPuzzleGraph_identifications {d m n B k:ℕ} (hd:2≤d) (hn:0<n) (hmB:m≤B)
    {T:motionDomain d hd B n→ℝ} {u:Fin k→ℂ}
    (hTH:∀c:motionDomain d hd B n,greenPotential d c 0<T c)
    (hu:∀i,u i∈eventualPhaseSet d m n) (hInj:Injective u)
    (P:∀i:Fin k,MarkedProfile d m n B hd (u i) T)
    {W:Set (motionDomain d hd B n)} (hW:IsPreconnected W)
    {c c':motionDomain d hd B n} (hc:c∈W) (hc':c'∈W) {x y:RayGraphIndex k}
    (hEq:movingPuzzleGraph hd P (c,x)=movingPuzzleGraph hd P (c,y)):
    movingPuzzleGraph hd P (c',x)=movingPuzzleGraph hd P (c',y):=by
  have hT(a:motionDomain d hd B n):0<T a:=(greenPotential_nonneg d hd a 0).trans_lt (hTH a)
  have hHt:labelHeight x=labelHeight y:=mul_left_cancel₀ (hT c).ne' (by
    rw [←movingPuzzleGraph_green hd hTH P c x,←movingPuzzleGraph_green hd hTH P c y,hEq])
  have hNorm(i:Fin k):‖u i‖=1:=(hu i).1
  by_cases hOne:labelHeight x=1
  · have hy1:labelHeight y=1:=hHt.symm.trans hOne
    have hXHi(a:motionDomain d hd B n):greenPotential d a 0<T a*labelHeight x:=by rw [hOne,mul_one];exact hTH a
    have hYHi(a:motionDomain d hd B n):greenPotential d a 0<T a*labelHeight y:=by rw [hy1,mul_one];exact hTH a
    rw [movingPuzzleGraph_high hd P c x (hXHi c),movingPuzzleGraph_high hd P c y (hYHi c)] at hEq
    have hΦ:=congrArg (fun z=>globalPhi d hd c z) hEq
    change globalPhi d hd c (rayPt _ c (labelPhase u x) (T c*labelHeight x))=
      globalPhi d hd c (rayPt _ c (labelPhase u y) (T c*labelHeight y)) at hΦ
    have hxΦ:globalPhi d hd c (rayPt (fun q=>globalChi d hd q.1 q.2) c (labelPhase u x) (T c*labelHeight x))=
        (Real.exp (T c*labelHeight x):ℂ)*labelPhase u x:=
      ray_phi_any (globalChart d hd) (norm_labelPhase hNorm x) (hXHi c)
    have hyΦ:globalPhi d hd c (rayPt (fun q=>globalChi d hd q.1 q.2) c (labelPhase u y) (T c*labelHeight y))=
        (Real.exp (T c*labelHeight y):ℂ)*labelPhase u y:=
      ray_phi_any (globalChart d hd) (norm_labelPhase hNorm y) (hYHi c)
    rw [hxΦ,hyΦ,hHt] at hΦ
    have he:=mul_left_cancel₀ (ofReal_ne_zero.mpr (Real.exp_pos _).ne') hΦ
    rw [movingPuzzleGraph_high hd P c' x (hXHi c'),movingPuzzleGraph_high hd P c' y (hYHi c'),hHt,he]
  · by_cases hZero:labelHeight x=0
    · have hy0:labelHeight y=0:=hHt.symm.trans hZero
      cases x with
      | inl w=>norm_num [labelHeight] at hZero
      | inr a=>
        cases y with
        | inl w=>norm_num [labelHeight] at hy0
        | inr b=>
          change (a.2:ℝ)=0 at hZero
          change (b.2:ℝ)=0 at hy0
          change (P a.1).X (1-(a.2:ℝ),c)=(P b.1).X (1-(b.2:ℝ),c) at hEq
          rw [hZero,hy0,sub_zero] at hEq
          have he:=(actual_eventual_colanding_invariant_on_preconnected_domain
            (markedEndpoint_continuous hd (P a.1)) (markedEndpoint_continuous hd (P b.1))
            (P a.1).endpoint (P b.1).endpoint hW hc hc').1 hEq
          change (P a.1).X (1-(a.2:ℝ),c')=(P b.1).X (1-(b.2:ℝ),c')
          rwa [hZero,hy0,sub_zero]
    · have hPos:0<labelHeight x:=lt_of_le_of_ne (labelHeight_nonneg x) (Ne.symm hZero)
      have hyOne:labelHeight y≠1:=fun h=>hOne (hHt.trans h)
      cases x with
      | inl w=>exact False.elim (hOne rfl)
      | inr a=>
        cases y with
        | inl w=>exact False.elim (hyOne rfl)
        | inr b=>
          change (a.2:ℝ)=(b.2:ℝ) at hHt
          change 0<(a.2:ℝ) at hPos
          have hTime:1-(a.2:ℝ)=1-(b.2:ℝ):=by rw [hHt]
          have hp:(1-(a.2:ℝ),c)∈Ico (0:ℝ) 1×ˢ(univ:Set (motionDomain d hd B n)):=
            ⟨⟨by linarith [a.2.2.2],by linarith⟩,mem_univ _⟩
          change (P a.1).X (1-(a.2:ℝ),c)=(P b.1).X (1-(b.2:ℝ),c) at hEq
          rw [←hTime] at hEq
          have hPh:=markedProfile_phase_eq_positive hd hn hmB (hu a.1) (hu b.1) hTH (P a.1) (P b.1) hp hEq
          have he:a=b:=Prod.ext (hInj hPh) (Subtype.ext hHt)
          rw [he]

theorem movingPuzzleGraph_avoids_critical {d m n B k j:ℕ} (hd:2≤d) (hn:0<n) (hBound:j+m+n≤B)
    {T:motionDomain d hd B n→ℝ} {u:Fin k→ℂ}
    (hTH:∀c:motionDomain d hd B n,greenPotential d c 0<T c)
    (hTj:∀c:motionDomain d hd B n,greenPotential d c (criticalOrbit d c j)<T c)
    (hu:∀i,u i∈eventualPhaseSet d m n)
    (P:∀i:Fin k,MarkedProfile d m n B hd (u i) T)
    (c:motionDomain d hd B n) (x:RayGraphIndex k):
    movingPuzzleGraph hd P (c,x)≠criticalOrbit d c j:=by
  cases x with
  | inl w=>
    intro h
    have he:=movingPuzzleGraph_green hd hTH P c (Sum.inl w)
    rw [h] at he
    change greenPotential d c (criticalOrbit d c j)=T c*1 at he
    rw [mul_one] at he
    exact (hTj c).ne he
  | inr a=>
    exact markedProfile_avoids_criticalOrbit hd hn hBound (hu a.1) hTH (P a.1)
      (p:=(1-(a.2:ℝ),c)) ⟨⟨by linarith [a.2.2.2],by linarith [a.2.2.1]⟩,mem_univ _⟩

theorem movingPuzzleGraph_avoids_high_sample {d m n B k:ℕ} (hd:2≤d)
    {T:motionDomain d hd B n→ℝ} {u:Fin k→ℂ}
    (hTH:∀c:motionDomain d hd B n,greenPotential d c 0<T c)
    (hHalf:∀c:motionDomain d hd B n,greenPotential d c 0<T c/2)
    (hu:∀i,u i∈eventualPhaseSet d m n)
    (P:∀i:Fin k,MarkedProfile d m n B hd (u i) T)
    {s:ℂ} (hs:‖s‖=1) (hSu:∀i,s≠u i)
    (c:motionDomain d hd B n) (x:RayGraphIndex k):
    movingPuzzleGraph hd P (c,x)≠rayPt (fun p=>globalChi d hd p.1 p.2) c s (T c/2):=by
  intro h
  have hT:0<T c:=(greenPotential_nonneg d hd c 0).trans_lt (hTH c)
  have he:=movingPuzzleGraph_green hd hTH P c x
  rw [h,ray_green_any (globalChart d hd) hs (hHalf c)] at he
  have hHt:labelHeight x=1/2:=mul_left_cancel₀ hT.ne' (by rw [←he];ring)
  have hHx:greenPotential d c 0<T c*labelHeight x:=by rw [hHt];convert hHalf c using 1 <;> ring
  rw [movingPuzzleGraph_high hd P c x hHx] at h
  have hΦ:=congrArg (fun z=>globalPhi d hd c z) h
  change globalPhi d hd c (rayPt _ c (labelPhase u x) (T c*labelHeight x))=
    globalPhi d hd c (rayPt _ c s (T c/2)) at hΦ
  have hxΦ:globalPhi d hd c (rayPt (fun q=>globalChi d hd q.1 q.2) c (labelPhase u x) (T c*labelHeight x))=
      (Real.exp (T c*labelHeight x):ℂ)*labelPhase u x:=
    ray_phi_any (globalChart d hd) (norm_labelPhase (fun i=>(hu i).1) x) hHx
  have hsΦ:globalPhi d hd c (rayPt (fun q=>globalChi d hd q.1 q.2) c s (T c/2))=(Real.exp (T c/2):ℂ)*s:=
    ray_phi_any (globalChart d hd) hs (hHalf c)
  rw [hxΦ,hsΦ,←he] at hΦ
  have hPh:=mul_left_cancel₀ (ofReal_ne_zero.mpr (Real.exp_pos _).ne') hΦ
  cases x with
  | inl w=>norm_num [labelHeight] at hHt
  | inr a=>exact hSu a.1 hPh.symm

/-- On M the moving graph is exactly the canonical ordinary actual
finite graph, when the outer level equals one. This includes its
true landing endpoints, not an abstract graph correspondence. -/
theorem movingPuzzleGraph_eq_canonical {d m n B k:ℕ} (hd:2≤d)
    {T:motionDomain d hd B n→ℝ} {u:Fin k→ℂ}
    (P:∀i:Fin k,MarkedProfile d m n B hd (u i) T)
    (c:motionDomain d hd B n) (hc:(c:ℂ)∈multibrotSet d) (hT:T c=1):
    (fun x=>movingPuzzleGraph hd P (c,x))=
      canonicalGraphPoint (fun p=>globalChi d hd p.1 p.2) u c:=by
  funext x
  cases x with
  | inl w=>simp [movingPuzzleGraph,canonicalGraphPoint,hT]
  | inr a=>
    by_cases hs:(a.2:ℝ)=0
    · change (P a.1).X (1-(a.2:ℝ),c)=
        (if (a.2:ℝ)=0 then landingPoint (fun p=>globalChi d hd p.1 p.2) c (u a.1)
          else rayPt (fun p=>globalChi d hd p.1 p.2) c (u a.1) a.2)
      simpa only [hs,sub_zero,if_true] using (landingPoint_eq ((P a.1).lands c hc)).symm
    · have hPos:0<(a.2:ℝ):=lt_of_le_of_ne a.2.2.1 (Ne.symm hs)
      have hH:greenPotential d c 0<T c*(1-(1-(a.2:ℝ))):=by
        rw [greenPotential_zero_of_mem hd hc,hT,sub_sub_cancel,one_mul];exact hPos
      have he:=(P a.1).high (1-(a.2:ℝ),c) ⟨⟨by linarith [a.2.2.2],by linarith [a.2.2.1]⟩,mem_univ _⟩ hH
      change (P a.1).X (1-(a.2:ℝ),c)=
        (if (a.2:ℝ)=0 then landingPoint (fun p=>globalChi d hd p.1 p.2) c (u a.1)
          else rayPt (fun p=>globalChi d hd p.1 p.2) c (u a.1) a.2)
      rw [if_neg hs]
      simpa only [hT,sub_sub_cancel,one_mul] using he

/-- Actual invariant position of every critical-orbit point relative
to every genuine finite rational ray graph, for any two
finite-cut-indistinguishable all-repelling infinite-orbit parameters.
It is strictly stronger than equality of the rational lamination:
the actual critical itinerary is now also matched. -/
theorem actual_critical_piece_position_of_indistinguishable {d m n k j:ℕ} (hd:2≤d) (hn:0<n)
    {u:Fin k→ℂ} (hu:∀i,u i∈eventualPhaseSet d m n) (hInj:Injective u)
    {s:ℂ} (hs:‖s‖=1) (hSu:∀i,s≠u i)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d)
    (hCut:Indistinguishable d a b):
    criticalOrbit d a j∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s a ↔
      criticalOrbit d b j∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s b:=by
  classical
  let B:=j+m+n
  let F:=eventualForbidden d hd B n
  let U:=motionDomain d hd B n
  let T:U→ℝ:=fun c=>1+2*((d:ℝ)^j*greenPotential d c 0)
  have hTC:Continuous T:=by
    exact continuous_const.add (continuous_const.mul (continuous_const.mul ((continuous_parameterPotential d hd).comp continuous_subtype_val)))
  have hLe(c:U):greenPotential d c 0≤(d:ℝ)^j*greenPotential d c 0:=
    le_mul_of_one_le_left (greenPotential_nonneg d hd c 0) (one_le_pow₀ (by exact_mod_cast (show 1≤d by omega)))
  have hTH(c:U):greenPotential d c 0<T c:=by
    have he:=hLe c
    have hg:=greenPotential_nonneg d hd c 0
    dsimp [T];linarith
  have hHalf(c:U):greenPotential d c 0<T c/2:=by have he:=hLe c;dsimp [T];linarith
  have hTj(c:U):greenPotential d c (criticalOrbit d c j)<T c:=by
    rw [greenPotential_criticalOrbit d hd]
    have hN:0≤(d:ℝ)^j*greenPotential d c 0:=mul_nonneg (pow_nonneg (by positivity:(0:ℝ)≤d) _) (greenPotential_nonneg d hd c 0)
    dsimp [T];linarith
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
  let g:V→ℂ:=fun c=>criticalOrbit d (c.val:ℂ) j
  have hf:Continuous f:=by
    let J:V→(ℂ × ℂ):=fun c=>(c.val,(Real.exp (T c.val/2):ℂ)*s)
    have hJ:Continuous J:=(continuous_subtype_val.comp continuous_subtype_val).prodMk
      ((continuous_ofReal.comp (Real.continuous_exp.comp ((hTC.comp continuous_subtype_val).div_const _))).mul continuous_const)
    exact (globalChart d hd).chi_cont.comp_continuous hJ (fun c=>target_any hs (hHalf c.val))
  have hg:Continuous g:=(continuous_criticalOrbit d j).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hfA:∀c x,G (c,x)≠f c:=fun c x=>movingPuzzleGraph_avoids_high_sample hd hTH hHalf hu P hs hSu c.val x
  have hgA:∀c x,G (c,x)≠g c:=fun c x=>movingPuzzleGraph_avoids_critical hd hn (le_rfl: j+m+n≤B) hTH hTj hu P c.val x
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
  change g aa∈connectedComponentIn (range fun x=>G (aa,x))ᶜ (f aa) ↔
    g bb∈connectedComponentIn (range fun x=>G (bb,x))ᶜ (f bb)
  constructor
  · intro h
    by_contra hn
    exact MovingGraphSeparation.separated_const hG hRel' hf hg hfA hgA (s₀:=bb) hn aa h
  · intro h
    by_contra hn
    exact MovingGraphSeparation.separated_const hG hRel' hf hg hfA hgA (s₀:=aa) hn bb h

end GeneralMultibrot.ActualFiniteCutCriticalItinerary
