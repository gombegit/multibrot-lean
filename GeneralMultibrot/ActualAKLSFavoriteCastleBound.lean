/- Deep-case physical AKLS modulus transfer inside a literal KL
castle and above its king. The genuine first castle return cannot
precede t. Its actual image from A to W is either U itself or a
true deeper return cell in W. All-return control in W supplies the
buffer, including the k=2 literal-king case. -/
module
public import GeneralMultibrot.ActualAKLSFavoriteCascadeOrder
public import GeneralMultibrot.ActualAKLSReturnModulusBounds
public import GeneralMultibrot.ActualKLKingBuffers
public import GeneralMultibrot.ActualPairedFavoriteNest

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualKLBaseLandingExtension GeneralMultibrot.ActualKLRingModuli
open GeneralMultibrot.ActualPhysicalPullbackModulus GeneralMultibrot.ActualKLFiberTelescope
open GeneralMultibrot.ActualAKLSLandingModulus GeneralMultibrot.ActualAKLSChildReturnModulus
open GeneralMultibrot.ActualAKLSReturnModulusBounds GeneralMultibrot.ActualPairedFavoriteNest
open GeneralMultibrot.ActualShieldedChildBranch GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.ActualReturnDegree GeneralMultibrot.ActualKLKingBuffers
open GeneralMultibrot.ActualKLKingChildOrder GeneralMultibrot.ActualAKLSFavoriteCascadeOrder
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.ActualPrimitiveNestCutAvoidance
namespace GeneralMultibrot.ActualAKLSFavoriteCastleBound
set_option maxHeartbeats 6000000

theorem actual_favorite_castle_mod_bound_with_L {L:ℝ}(hL:0<L)
    (hψ:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    {d n r k t s q e:ℕ}(hd:2≤d)(hr:2≤r)(hk:1<k)(ht:r*k<t)(hs:0<s)(he:0<e)
    {c b:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {R:ℝ}(hR:0<R)
    (hShieldV:Disjoint (closure (centralPiece hd c b R (n+1)))
      (completeRaySet hd c (pulledPhases d n (actualLandedPhases d hd c b))))
    (hRet:criticalOrbit d c r∈centralPiece hd c b R (n+1))
    (hFirst:∀i:ℕ,0 < i → i < r → criticalOrbit d c i∉centralPiece hd c b R (n+1))
    (hBefore:∀j<k,criticalOrbit d c (r*j)∈centralPiece hd c b R (n+1+r))
    (hExit:criticalOrbit d c (r*k)∉centralPiece hd c b R (n+1+r))
    (hLater:∀i:ℕ,r*k < i → i < t → criticalOrbit d c i∉centralPiece hd c b R (n+1+r))
    (hHit:criticalOrbit d c t∈centralPiece hd c b R (n+1+r))
    (hDiag:∀i:ℕ,0 < i → i < t → criticalOrbit d c i∉centralPiece hd c b R (n+1+r+t-i))
    (hRetU:criticalOrbit d c s∈centralPiece hd c b R (n+1+r*k))
    (hFirstU:∀i:ℕ,0 < i → i < s → criticalOrbit d c i∉centralPiece hd c b R (n+1+r*k))
    (hDepth:n+1+r*k<q)(hDepth':q≤n+1+r+t)
    (hRetQ:criticalOrbit d c e∈centralPiece hd c b R q)
    {δ:ℝ}(hδW:AllReturnModGE hd c b R (n+1+r) δ):
    δ≤(16*L^2)^3*(d:ℝ)*physicalMod (centralPiece hd c b R q) (centralPiece hd c b R (q+e)):=by
  let f:=criticalIter d c
  let Y:=centralPiece hd c b R
  let v:=n+1
  let w:=v+r
  let u:=v+r*k
  let V:=Y v
  let W:=Y w
  let U:=Y u
  let A:=Y (w+t)
  let Z:=Y (u+s)
  let Q:=Y q
  let P:=Y (q+e)
  let K:=16*L^2
  have hK:0<K:=by dsimp [K];positivity
  have hr0:0<r:=by omega
  have hk0:0<k:=by omega
  have ht0:0<t:=by omega
  have hRu:r<r*k:=by
    have H:=Nat.mul_le_mul_left r (show 2≤k by omega)
    rw [mul_two] at H
    omega
  have hWu:w<u:=by dsimp [w,u,v];omega
  have anti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  have hUW:U⊆W:=anti hWu.le
  have hQU:Q⊆U:=anti hDepth.le
  have hAQ:A⊆Q:=anti hDepth'
  have hShieldW:=actual_kl_cascade_shields hd hr0 hc hb hR hShieldV hRet hFirst hBefore 1 (by omega)
  have hShieldW':Disjoint (closure W) (completeRaySet hd c (pulledPhases d (n+r) (actualLandedPhases d hd c b))):=by
    simpa [W,Y,w,v,mul_one,Nat.add_assoc,Nat.add_comm r 1] using hShieldW
  have hShieldU:=actual_kl_cascade_shields hd hr0 hc hb hR hShieldV hRet hFirst hBefore k le_rfl
  have hShieldU':Disjoint (closure U) (completeRaySet hd c (pulledPhases d (n+r*k) (actualLandedPhases d hd c b))):=by
    simpa [U,Y,u,v,Nat.add_assoc,Nat.add_comm (r*k) 1] using hShieldU
  have hts:t≤s:=by
    by_contra! h
    exact actual_king_castle_no_positive_return_before hd hr hc hb hR hShieldV hRet hFirst hk0 ht hBefore hExit hLater hHit s hs h hRetU
  have hse:s≤e:=by by_contra! h;exact hFirstU e he h (hQU hRetQ)
  have hPsub:P⊆Z:=anti (by dsimp [u];omega)
  obtain ⟨LA,hAV,hAU,hAEq,_,_,_,_,hShieldA,hAImg,hAProp,hADeg⟩:=
    actual_shielded_central_child_branch hd ht0 hc hb hR (n:=n+r)
      (by simpa [W,Y,w,v,Nat.add_assoc,Nat.add_comm r 1] using hShieldW')
      (by simpa [Nat.add_assoc,Nat.add_comm r 1] using hHit)
      (by simpa [Nat.add_assoc,Nat.add_comm r 1] using hDiag)
  obtain ⟨LZ,hZV,hZU,_,_,_,_,_,hShieldZ,hZImg,hZProp,hZDeg⟩:=
    actual_shielded_central_child_branch hd hs hc hb hR (n:=n+r*k)
      (by simpa [U,Y,u,v,Nat.add_assoc,Nat.add_comm (r*k) 1] using hShieldU')
      (by simpa [Nat.add_assoc,Nat.add_comm (r*k) 1] using hRetU)
      (fun i hi his h=>hFirstU i hi his (anti (show n+1+r*k≤n+r*k+1+s-i by omega) h))
  have hAV':LA.V=W:=by simpa [W,Y,w,v,Nat.add_assoc,Nat.add_comm r 1] using hAV
  have hAU':LA.U=A:=by simpa [A,Y,w,v,Nat.add_assoc,Nat.add_comm r 1] using hAU
  have hZV':LZ.V=U:=by simpa [U,Y,u,v,Nat.add_assoc,Nat.add_comm (r*k) 1] using hZV
  have hZU':LZ.U=Z:=by simpa [Z,Y,u,v,Nat.add_assoc,Nat.add_comm (r*k) 1] using hZU
  have hZclA:closure Z⊆A:=by
    change closure (Y (u+s))⊆Y (w+t)
    have hEq:u+s=n+r*k+s+1:=by dsimp [u,v];omega
    rw [hEq]
    apply actual_shielded_child_compact_in_intermediate hd hc hb hR (m:=n+r*k+s)
      (show w+t≤n+r*k+s by dsimp [w,v];omega)
    simpa [hZU,Nat.add_assoc,Nat.add_comm s 1] using hShieldZ
  have hPclA:closure P⊆A:=(closure_mono hPsub).trans hZclA
  have hJ(y:ℕ):TauCeti.IsJordanDomain (Y y):=actual_central_piece_jordan hd hc hb hDiv hR y
  have hWJ:TauCeti.IsJordanDomain W:=hJ _
  have hUJ:TauCeti.IsJordanDomain U:=hJ _
  have hAJ:TauCeti.IsJordanDomain A:=hJ _
  have hZJ:TauCeti.IsJordanDomain Z:=hJ _
  have hQJ:TauCeti.IsJordanDomain Q:=hJ _
  have hPJ:TauCeti.IsJordanDomain P:=hJ _
  have hAImg':f^[t] '' A=W:=by rwa [hAU',hAV'] at hAImg
  have hAP(D:Set ℂ)(hD:IsCompact D)(hDW:D⊆W):IsCompact (A∩f^[t] ⁻¹'D):=by
    rw [←hAU'];exact hAProp D hD (hAV'.symm ▸ hDW)
  have hAFib:FiberBound (f^[t]) A W d:=by
    have H:=(actual_shielded_child_all_fiber_bound hd ht0 hc hb hR (n:=n+r)
      (by simpa [W,Y,w,v,Nat.add_assoc,Nat.add_comm r 1] using hShieldW')
      (by simpa [Nat.add_assoc,Nat.add_comm r 1] using hHit)
      (by simpa [Nat.add_assoc,Nat.add_comm r 1] using hDiag)).2
    simpa [A,W,Y,w,v,Nat.add_assoc,Nat.add_comm r 1] using H
  have hZImg':f^[s] '' Z=U:=by rwa [hZU',hZV'] at hZImg
  have hZE:Z=connectedComponentIn (f^[s] ⁻¹' U) 0:=(actual_inverse_central_piece_at_depth hd hc hb 0 hRetU).symm
  let a:=f^[t] 0
  let X:=fixedDepthCell hd c b R (u+s-t) a
  have hHitX:f^[s-t] a∈U:=by dsimp [a];rw [←iterate_add_apply,Nat.sub_add_cancel hts];exact hRetU
  have hXImg:f^[t] '' Z=X:=by
    rw [hZE,phase_image_component hd c hts hUJ.isOpen hUJ.isBounded hRetU]
    simpa [X,a,Nat.add_sub_assoc hts] using actual_inverse_central_piece_at_depth hd hc hb a hHitX
  have h0Z:(0:ℂ)∈Z:=(actual_central_piece_base_properties (l:=u+s) hd hc hb hR).2.2.2.2
  have hXa:a∈X:=hXImg ▸ mem_image_of_mem _ h0Z
  have hXBound:TauCeti.IsJordanDomain X∧closure X⊆W∧δ≤K*physicalMod W X:=by
    by_cases hst:s=t
    · have hX: X=U:=by rw [←hXImg,←hst];exact hZImg'
      have hKing:=actual_king_first_or_second_child hd hr hc hb hR hShieldV hRet hFirst hk0 ht hBefore hExit hLater hHit
      rcases hKing with ⟨h,_⟩|⟨_,hrW,hFirstW,_,_,_,_⟩
      · omega
      let Z₁:=Y (w+r)
      have hZ₁W:closure Z₁⊆W:=by
        obtain ⟨Lz,hZv,hZu,_,_,_⟩:=actual_kl_cascade_branch hd hr0 hc hb hR hShieldV hRet hFirst hBefore
          (j:=1) hk
        have h1:Lz.V=W:=by simpa [W,Y,w,v,mul_one,Nat.add_assoc,Nat.add_comm r 1] using hZv
        have h2:Lz.U=Z₁:=by simpa [Z₁,Y,w,v,mul_two,Nat.add_assoc,Nat.add_comm (r+r) 1] using hZu
        rw [←h2,←h1];exact Lz.closureIn
      have hUsub:U⊆Z₁:=anti (by
        have H:=Nat.mul_le_mul_left r (show 2≤k by omega)
        rw [mul_two] at H
        dsimp [u,w,v]
        omega)
      have hUcl:closure U⊆closure Z₁:=closure_mono hUsub
      have hUN:closure U⊆W:=hUcl.trans hZ₁W
      have hEq:Z₁=connectedComponentIn (f^[r] ⁻¹'W) 0:=(actual_inverse_central_piece_at_depth hd hc hb 0 hrW).symm
      have hFirstMod:δ≤physicalMod W Z₁:=by
        rw [hEq];exact hδW 0 r hr0 (actual_central_piece_base_properties (l:=w) hd hc hb hR).2.2.2.2 hrW hFirstW
      have H:=actual_physical_inner_mono_relaxed hL hψ hWJ hUJ (hJ _) hUN hZ₁W hUcl
      rw [hX]
      exact ⟨hUJ,hUN,hFirstMod.trans H⟩
    · have hst':t<s:=lt_of_le_of_ne hts (Ne.symm hst)
      have hHitW:f^[s-t] a∈W:=hUW hHitX
      obtain ⟨hXJ,hXN,hδ⟩:=actual_deeper_return_cell_mod_with_L hL hψ hd (j:=s-t) (by omega)
        hc hb hDiv hR (n:=n+r)
        (by simpa [W,Y,w,v,Nat.add_assoc,Nat.add_comm r 1] using hShieldW')
        (by simpa [a,f,criticalOrbit,w,v,Nat.add_assoc,Nat.add_comm r 1] using hHit)
        (by simpa [W,Y,w,v,Nat.add_assoc,Nat.add_comm r 1] using hHitW)
        (show n+r+1+(s-t)≤u+s-t by dsimp [u,v];omega)
        hXa (by simpa [Nat.add_assoc,Nat.add_comm r 1] using hδW)
      exact ⟨hXJ,by simpa [W,Y,w,v,Nat.add_assoc,Nat.add_comm r 1] using hXN,
        by simpa [W,Y,w,v,K,Nat.add_assoc,Nat.add_comm r 1] using hδ⟩
  have hMapX:MapsTo (f^[t]) (closure Z) (closure X):=
    ((show MapsTo (f^[t]) Z X from fun z hz=>hXImg ▸ mem_image_of_mem _ hz).mono_right subset_closure).closure_left
      (return_continuous d c t) isClosed_closure
  have hCov:=actual_physical_pullback_mod_ge_with_L hL hψ hAJ hZJ hWJ hXBound.1 hZclA hXBound.2.1
    (iterate_holo d c t) hAImg' hAP hAFib hMapX
  have hIn:=actual_physical_inner_mono_relaxed hL hψ hAJ hPJ hZJ hPclA hZclA (closure_mono hPsub)
  have hOut:=physicalMod_outer_mono hAJ hQJ hPJ hPclA hAQ
  calc
    _≤K*physicalMod W X:=hXBound.2.2
    _≤K*((K*(d:ℝ))*physicalMod A Z):=mul_le_mul_of_nonneg_left hCov hK.le
    _≤K*((K*(d:ℝ))*(K*physicalMod A P)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIn (by positivity)) hK.le
    _≤K*((K*(d:ℝ))*(K*physicalMod Q P)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hOut hK.le) (by positivity)) hK.le
    _=_:=by dsimp [K,Q,P,Y];ring

end GeneralMultibrot.ActualAKLSFavoriteCastleBound
