/-
Actual critical-orbit puzzle itineraries for the genuine finite-cut
indistinguishable repelling pair. Every finite rational ray graph is
moved over the connected complement of a finite physical forbidden
cut with enlarged angular horizon. The graph's exact Green heights,
positive label incidence, regular endpoint incidence and critical
point exclusions are all genuine polynomial statements.
-/
module
public import GeneralMultibrot.ActualFiniteCutCriticalItinerary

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
namespace GeneralMultibrot.ActualExteriorCriticalItinerary
open GeneralMultibrot.ActualFiniteCutCriticalItinerary
set_option maxHeartbeats 4200000
theorem movingPuzzleGraph_avoids_high_level {d m n B k:ℕ} (hd:2≤d)
    {T:motionDomain d hd B n→ℝ} {u:Fin k→ℂ}
    (hTH:∀c:motionDomain d hd B n,greenPotential d c 0<T c)
    (hu:∀i,u i∈eventualPhaseSet d m n)
    (P:∀i:Fin k,MarkedProfile d m n B hd (u i) T)
    {s:ℂ} (hs:‖s‖=1) (hSu:∀i,s≠u i)
    (c:motionDomain d hd B n) {t:ℝ} (ht0:greenPotential d c 0<t) (ht1:t<T c) (x:RayGraphIndex k):
    movingPuzzleGraph hd P (c,x)≠rayPt (fun p=>globalChi d hd p.1 p.2) c s t:=by
  intro h
  have hT:0<T c:=(greenPotential_nonneg d hd c 0).trans_lt (hTH c)
  have he:=movingPuzzleGraph_green hd hTH P c x
  rw [h,ray_green_any (globalChart d hd) hs ht0] at he
  have hHt:T c*labelHeight x=t:=he.symm
  have hHx:greenPotential d c 0<T c*labelHeight x:=by rwa [hHt]
  rw [movingPuzzleGraph_high hd P c x hHx] at h
  have hΦ:=congrArg (fun z=>globalPhi d hd c z) h
  change globalPhi d hd c (rayPt _ c (labelPhase u x) (T c*labelHeight x))=
    globalPhi d hd c (rayPt _ c s t) at hΦ
  have hxΦ:globalPhi d hd c (rayPt (fun q=>globalChi d hd q.1 q.2) c (labelPhase u x) (T c*labelHeight x))=
      (Real.exp (T c*labelHeight x):ℂ)*labelPhase u x:=
    ray_phi_any (globalChart d hd) (norm_labelPhase (fun i=>(hu i).1) x) hHx
  have hsΦ:globalPhi d hd c (rayPt (fun q=>globalChi d hd q.1 q.2) c s t)=(Real.exp t:ℂ)*s:=
    ray_phi_any (globalChart d hd) hs ht0
  rw [hxΦ,hsΦ,hHt] at hΦ
  have hPh:=mul_left_cancel₀ (ofReal_ne_zero.mpr (Real.exp_pos _).ne') hΦ
  cases x with
  | inl w=>simp [labelHeight] at hHt; exact ht1.ne hHt.symm
  | inr a=>exact hSu a.1 hPh.symm


/-- Compare actual finite critical itinerary in M with the critical
parameter phase at any exterior point of the same finite-cut domain. -/
theorem actual_critical_piece_of_exterior_comparison {d m n k j:ℕ}
    (hd:2≤d)(hn:0<n)(hj:0<j)
    {u:Fin k→ℂ}(hu:∀i,u i∈eventualPhaseSet d m n)(hInj:Injective u)
    {s:ℂ}(hs:‖s‖=1)(hSu:∀i,s≠u i)
    {a b:ℂ}(ha:a∈multibrotSet d)
    (haOff:a∈motionDomain d hd (j+m+n) n)
    (hbComp:b∈connectedComponentIn (eventualForbidden d hd (j+m+n) n)ᶜ a)
    {v:ℂ}(hv:‖v‖=1)
    (hb:b∈phaseParameters d (fun p=>globalPhi d hd p.1 p.2) v):
    (∀i,v^(d^(j-1))≠u i) ∧
    (criticalOrbit d a j∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s a ↔
      rayPt (fun p=>globalChi d hd p.1 p.2) a (v^(d^(j-1))) (1/2)
        ∈canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s a):=by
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
  have haU:a∈U:=haOff
  have haW:a∈W:=mem_connectedComponentIn haU
  have hbW:b∈W:=hbComp
  have hbU:b∈U:=connectedComponentIn_subset _ _ hbW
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
  let s₂:ℂ:=v^(d^(j-1))
  have hs₂:‖s₂‖=1:=by simp [s₂,norm_pow,hv]
  let X:ℝ:=(d:ℝ)^j*greenPotential d b 0
  have hB0:0<greenPotential d b 0:=greenPotential_pos_of_not_mem hd hb.1
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hX:greenPotential d b 0<X:=lt_mul_of_one_lt_left hB0 (one_lt_pow₀ hdR hj.ne')
  have hX0:0<X:=hB0.trans hX
  have hXX:X<T bb.val/2:=by dsimp [T,bb,X];linarith
  have hXT:X<T bb.val:=by dsimp [T,bb,X];linarith
  have hXray:criticalOrbit d b j=rayPt (fun p=>globalChi d hd p.1 p.2) b s₂ X:=by
    have hIt:criticalOrbit d b j=orbitPoint d b b (j-1):=by
      calc
        criticalOrbit d b j=orbitPoint d b 0 ((j-1)+1):=by
          change orbitPoint d b 0 j=orbitPoint d b 0 ((j-1)+1)
          rw [Nat.sub_add_cancel (by omega:1≤j)]
        _=orbitPoint d b (orbitPoint d b 0 1) (j-1):=orbitPoint_add d b 0 (j-1) 1
        _=orbitPoint d b b (j-1):=by rw [orbitPoint_at_critical,criticalOrbit_one_of_pos (by omega:0<d)]
    have hBray:=phase_parameter_on_ray hd (globalChart d hd) hv hb
    have hbT:greenPotential d b 0<(d:ℝ)*greenPotential d b 0:=
      lt_mul_of_one_lt_left hB0 hdR
    have hPow:(d:ℝ)^(j-1)*((d:ℝ)*greenPotential d b 0)=X:=by
      calc
        (d:ℝ)^(j-1)*((d:ℝ)*greenPotential d b 0)=(d:ℝ)^(j-1+1)*greenPotential d b 0:=by rw [pow_succ];ring
        _=X:=by rw [Nat.sub_add_cancel (by omega:1≤j)]
    calc
      criticalOrbit d b j=orbitPoint d b b (j-1):=hIt
      _=orbitPoint d b (rayPt (fun p=>globalChi d hd p.1 p.2) b v ((d:ℝ)*greenPotential d b 0)) (j-1):=
        congrArg (fun z=>orbitPoint d b z (j-1)) hBray
      _=rayPt (fun p=>globalChi d hd p.1 p.2) b s₂ X:=by
        rw [map_iterate_ray_any hd (globalChart d hd) hv hbT,hPow]
  have hs₂u:∀i,s₂≠u i:=by
    intro i hi
    have hT0:0<T bb.val:=hX0.trans hXT
    let τ:unitInterval:=⟨X/T bb.val,⟨div_nonneg hX0.le hT0.le,(div_le_one hT0).2 hXT.le⟩⟩
    have hτ:T bb.val*(τ:ℝ)=X:=by dsimp [τ];field_simp
    have hGh:greenPotential d bb.val 0<T bb.val*labelHeight (Sum.inr (i,τ):RayGraphIndex k):=by
      rw [labelHeight,hτ];exact hX
    have hGx:=movingPuzzleGraph_high hd P bb.val (Sum.inr (i,τ)) hGh
    change G (bb,Sum.inr (i,τ))=rayPt _ b (u i) (T bb.val*(τ:ℝ)) at hGx
    rw [hτ,←hi,←hXray] at hGx
    exact hgA bb (Sum.inr (i,τ)) hGx
  let f₂:V→ℂ:=fun c=>rayPt (fun p=>globalChi d hd p.1 p.2) c.val s₂ (T c.val/2)
  have hf₂:Continuous f₂:=by
    let J:V→(ℂ × ℂ):=fun c=>(c.val,(Real.exp (T c.val/2):ℂ)*s₂)
    have hJ:Continuous J:=(continuous_subtype_val.comp continuous_subtype_val).prodMk
      ((continuous_ofReal.comp (Real.continuous_exp.comp ((hTC.comp continuous_subtype_val).div_const _))).mul continuous_const)
    exact (globalChart d hd).chi_cont.comp_continuous hJ (fun c=>target_any hs₂ (hHalf c.val))
  have hf₂A:∀c x,G (c,x)≠f₂ c:=fun c x=>movingPuzzleGraph_avoids_high_sample hd hTH hHalf hu P hs₂ hs₂u c.val x
  let ray:ℝ→ℂ:=rayPt (fun p=>globalChi d hd p.1 p.2) b s₂
  have hSegConn:IsPreconnected (ray '' Icc X (T bb.val/2)):=
    isPreconnected_Icc.image _ ((continuousOn_ray_any (globalChart d hd) hs₂).mono (fun t ht=>hX.trans_le ht.1))
  have hSegAvoid:ray '' Icc X (T bb.val/2)⊆(range fun x=>G (bb,x))ᶜ:=by
    rintro z ⟨t,ht,rfl⟩ ⟨x,hx⟩
    have ht0:greenPotential d bb.val 0<t:=hX.trans_le ht.1
    have ht1:t<T bb.val:=ht.2.trans_lt (by linarith [hXT,hX0])
    exact movingPuzzleGraph_avoids_high_level hd hTH hu P hs₂ hs₂u bb.val ht0 ht1 x hx
  have hf₂Seg:f₂ bb∈ray '' Icc X (T bb.val/2):=⟨T bb.val/2,⟨hXX.le,le_rfl⟩,rfl⟩
  have hgSeg:g bb∈ray '' Icc X (T bb.val/2):=⟨X,⟨le_rfl,hXX.le⟩,hXray.symm⟩
  have hBg:g bb∈connectedComponentIn (range fun x=>G (bb,x))ᶜ (f₂ bb):=
    hSegConn.subset_connectedComponentIn hf₂Seg hSegAvoid hgSeg
  have hAg:g aa∈connectedComponentIn (range fun x=>G (aa,x))ᶜ (f₂ aa):=by
    by_contra h
    exact MovingGraphSeparation.separated_const hG hRel' hf₂ hg hf₂A hgA (s₀:=aa) h bb hBg
  have hEqG:connectedComponentIn (range fun x=>G (aa,x))ᶜ (f₂ aa)=
      connectedComponentIn (range fun x=>G (aa,x))ᶜ (g aa):=connectedComponentIn_eq hAg
  refine ⟨hs₂u,?_⟩
  rw [show canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s a=
    canonicalPiece (fun p=>globalChi d hd p.1 p.2) u s (aa.val:ℂ) from rfl,hPiece aa ha]
  have hTaa:T aa.val=1:=hOne aa.val ha
  have hf₂aa:f₂ aa=rayPt (fun p=>globalChi d hd p.1 p.2) a s₂ (1/2):=by simp [f₂,hTaa,aa]
  rw [←hf₂aa]
  change g aa∈connectedComponentIn (range fun x=>G (aa,x))ᶜ (f aa) ↔
    f₂ aa∈connectedComponentIn (range fun x=>G (aa,x))ᶜ (f aa)
  constructor
  · intro h
    rw [connectedComponentIn_eq h,←hEqG]
    exact mem_connectedComponentIn (by rintro ⟨x,hx⟩;exact hf₂A aa x hx)
  · intro h
    rw [connectedComponentIn_eq h]
    exact hAg

end GeneralMultibrot.ActualExteriorCriticalItinerary
