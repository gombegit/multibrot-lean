/- AKLS Lemma 2.3 on actual puzzle return components. A uniform
factor replaces the sharp d in order to use the independently
proved physical energy comparison. The child is a genuine
sole-critical branch and cannot meet itself before its parent time.
-/
module
public import GeneralMultibrot.ActualAKLSLandingModulus
public import GeneralMultibrot.ActualShieldedChildBranch

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualGenericPuzzleJordan
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualKLBaseLandingExtension GeneralMultibrot.ActualKLRingModuli
open GeneralMultibrot.ActualAKLSLandingModulus GeneralMultibrot.ActualPhysicalPullbackModulus
open GeneralMultibrot.ActualKLFiberTelescope GeneralMultibrot.ActualShieldedChildBranch
open GeneralMultibrot.ActualShieldedGPLBranches GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualPrimitiveNestCutAvoidance
namespace GeneralMultibrot.ActualAKLSChildReturnModulus
set_option maxHeartbeats 6000000

/-- Every genuine degree-d child in the actual finite puzzle has
no self-intersection under a strictly intermediate iterate. -/
theorem actual_child_no_early_self_image {d v t:ℕ}(hd:2≤d){c b:ℂ}
    (hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0<R)
    (hRet:criticalOrbit d c t∈centralPiece hd c b R v)
    (hDiag:∀i:ℕ,0 < i → i < t → criticalOrbit d c i∉centralPiece hd c b R (v+t-i)):
    ∀j:ℕ,0 < j → j < t → Disjoint ((criticalIter d c)^[j] '' centralPiece hd c b R (v+t))
      (centralPiece hd c b R (v+t)):=by
  let f:=criticalIter d c
  let Y:=centralPiece hd c b R
  let V:=Y v
  let U:=Y (v+t)
  have hEq:U=connectedComponentIn (f^[t] ⁻¹' V) 0:=
    (actual_inverse_central_piece_at_depth hd hc hb 0 hRet).symm
  obtain ⟨hVo,_,hVb,_,_⟩:=actual_central_piece_base_properties (l:=v) hd hc hb hR
  have hFwd:=actual_fixed_portrait_forward hd hc.1 hb.periodic.2
  intro j hj hjt
  let a:=f^[j] 0
  let m:=t-j
  have hmj:m+j=t:=Nat.sub_add_cancel hjt.le
  have hRet':f^[m] a∈V:=by dsimp [a];rw [←iterate_add_apply,hmj];exact hRet
  have hImg:f^[j] '' U=fixedDepthCell hd c b R (v+m) a:=by
    rw [hEq,phase_image_component hd c hjt.le hVo hVb hRet,
      actual_inverse_central_piece_at_depth hd hc hb a hRet']
  apply disjoint_left.2
  intro z hz hzU
  have hZu:z∈fixedDepthCell hd c b R (v+t) 0:=hzU
  have hC:=fixed_depth_cell_anti hd hc.1 hb hR (0:ℂ) (show v+m≤v+t by dsimp [m];omega) hZu
  have hZ:z∈fixedDepthCell hd c b R (v+m) a:=by rw [←hImg];exact hz
  have he:fixedDepthCell hd c b R (v+m) a=centralPiece hd c b R (v+m):=by
    rw [show centralPiece hd c b R (v+m)=fixedDepthCell hd c b R (v+m) 0 from rfl]
    exact (connectedComponentIn_eq hZ).trans (connectedComponentIn_eq hC).symm
  have hA:a∈fixedDepthCell hd c b R (v+m) a:=by
    change a∈connectedComponentIn (puzzleRegion hd c
      (pulledPhases d (v+m) (actualLandedPhases d hd c b)) (R/(d:ℝ)^(v+m))) a
    rw [←actual_inverse_central_piece_at_depth hd hc hb a hRet']
    exact mem_connectedComponentIn hRet'
  rw [he] at hA
  exact hDiag j hj hjt (by simpa [a,f,m,criticalOrbit,Nat.add_sub_assoc hjt.le] using hA)

/-- Every actual return branch to a genuine child has an annulus
of uniformly controlled modulus in terms of the parent's first
child modulus. -/
theorem actual_akls_child_return_modulus_with_L {L:ℝ}(hL:0<L)
    (hψ:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    {d n r t s:ℕ}(hd:2≤d)(hr:0 < r)(ht:0 < t)(hs:0 < s)
    {c b a:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {R:ℝ}(hR:0<R)
    (hShield:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hRet0:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hFirst:∀i:ℕ,0 < i → i < r → criticalOrbit d c i∉centralPiece hd c b R (n+1))
    (hRet:criticalOrbit d c t∈centralPiece hd c b R (n+1))
    (hDiag:∀i:ℕ,0 < i → i < t → criticalOrbit d c i∉centralPiece hd c b R (n+1+t-i))
    (ha:a∈centralPiece hd c b R (n+1+t))
    (hHit:(criticalIter d c)^[s] a∈centralPiece hd c b R (n+1+t))
    (hBefore:∀i:ℕ,0 < i → i < s → (criticalIter d c)^[i] a∉centralPiece hd c b R (n+1+t)):
    let Y:=centralPiece hd c b R
    let U:=Y (n+1+t)
    let Ω:=connectedComponentIn (((criticalIter d c)^[s])⁻¹' U) a
    TauCeti.IsJordanDomain Ω∧closure Ω⊆U∧
    physicalMod (Y (n+1)) (Y (n+1+r))≤(16*L^2)^3*(d:ℝ)*physicalMod U Ω:=by
  let f:=criticalIter d c
  let Y:=centralPiece hd c b R
  let v:=n+1
  let V:=Y v
  let U:=Y (v+t)
  let W:=Y (v+r)
  let Ω:=connectedComponentIn (f^[s] ⁻¹' U) a
  have hrt:r≤t:=by by_contra! h;exact hFirst t ht h hRet
  obtain ⟨La,hVa,hUa,hEqA,hCpA,hBndA,hFullA,hSkipA,hAvoidA,hImgA,hPropA,hDegA⟩:=
    actual_shielded_central_child_branch hd ht hc hb hR hShield hRet hDiag
  have hUJ:TauCeti.IsJordanDomain U:=actual_central_piece_jordan hd hc hb hDiv hR _
  have hVJ:TauCeti.IsJordanDomain V:=actual_central_piece_jordan hd hc hb hDiv hR _
  have hUa':La.U=U:=hUa
  have hVa':La.V=V:=hVa
  have hMap:f^[t] '' U=V:=by rw [←hUa',←hVa'];exact hImgA
  have hProper(K:Set ℂ)(hK:IsCompact K)(hKV:K⊆V):IsCompact (U∩f^[t] ⁻¹'K):=by
    rw [←hUa'];exact hPropA K hK (hVa'.symm ▸ hKV)
  have hFib:FiberBound (f^[t]) U V d:=
    (actual_shielded_child_all_fiber_bound hd ht hc hb hR hShield hRet hDiag).2
  obtain ⟨Lw,hWv,hWu,_,_,_,_,_,_⟩:=actual_primitive_central_first_return_branch hd hr hc hb hR hShield hRet0 hFirst
  have hWu':Lw.U=W:=hWu
  have hWv':Lw.V=V:=hWv
  have hWNest:closure W⊆V:=by rw [←hWu',←hWv'];exact Lw.closureIn
  obtain ⟨_,hΩJ,hΩNest,_,_,_,_,_,_,_⟩:=actual_shielded_first_return_branch hd hs hc hb hDiv hR
    (n:=n+t) (by simpa [hUa,Nat.add_assoc,Nat.add_comm t 1] using hAvoidA)
    (by simpa [v,Nat.add_assoc,Nat.add_comm t 1] using ha)
    (by simpa [v,Nat.add_assoc,Nat.add_comm t 1] using hHit)
    (by simpa [v,Nat.add_assoc,Nat.add_comm t 1] using hBefore)
  have hΩJ':TauCeti.IsJordanDomain Ω:=by simpa [Ω,U,Y,v,Nat.add_assoc,Nat.add_comm t 1] using hΩJ
  have hΩN':closure Ω⊆U:=by simpa [Ω,U,Y,v,Nat.add_assoc,Nat.add_comm t 1] using hΩNest
  have hts:t≤s:=by
    by_contra! h
    exact disjoint_left.1 (actual_child_no_early_self_image hd hc hb hR hRet hDiag s hs h)
      (mem_image_of_mem _ ha) hHit
  let m:=s-t
  let a':=f^[t] a
  let D':=fixedDepthCell hd c b R ((v+t)+m) a'
  have ha':a'∈V:=by rw [←hMap];exact mem_image_of_mem _ ha
  have hmHit:f^[m] a'∈U:=by dsimp [a'];rw [←iterate_add_apply,Nat.sub_add_cancel hts];exact hHit
  have hDimg:f^[t] '' Ω=D':=by
    rw [phase_image_component hd c hts hUJ.isOpen hUJ.isBounded hHit]
    exact actual_inverse_central_piece_at_depth hd hc hb a' hmHit
  obtain ⟨hEJ,hDJ,hDN,hLower⟩:=actual_landing_buffer_mod_lower_with_L hL hψ hd hr hc hb hDiv hR
    (v:=v) (r:=r) (l:=v+t) (m:=m) (s:=0) (a:=a') hFirst hWNest (by omega) ha' hmHit
    (fun i hi=>(Nat.not_lt_zero i hi).elim)
  have hE:fixedDepthCell hd c b R (v+0) a'=V:=by
    rw [Nat.add_zero]
    exact (connectedComponentIn_eq ha').symm
  rw [hE] at hDN hLower
  have hAB:MapsTo (f^[t]) (closure Ω) (closure D'):=
    ((show MapsTo (f^[t]) Ω D' from fun z hz=>hDimg ▸ mem_image_of_mem _ hz).mono_right subset_closure).closure_left
      (return_continuous d c t) isClosed_closure
  have hCov:=actual_physical_pullback_mod_ge_with_L hL hψ hUJ hΩJ' hVJ hDJ hΩN' hDN
    (iterate_holo d c t) hMap hProper hFib hAB
  refine ⟨hΩJ',hΩN',?_⟩
  change physicalMod V W≤(16*L^2)^3*(d:ℝ)*physicalMod U Ω
  calc
    _≤(16*L^2)^2*physicalMod V D':=hLower
    _≤(16*L^2)^2*((16*L^2*(d:ℝ))*physicalMod U Ω):=mul_le_mul_of_nonneg_left hCov (sq_nonneg _)
    _=_:=by ring

end GeneralMultibrot.ActualAKLSChildReturnModulus
