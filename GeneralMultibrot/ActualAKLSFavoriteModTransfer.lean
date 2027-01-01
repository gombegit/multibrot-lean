/- Actual AKLS Proposition 2.5 transfer to the genuine favorite
nest for the literal KL king dynasty. The potentially different
oldest-unspoiled convention is not identified with this dynasty.
The uniform positive bound may depend on the given model pair,
which is all the rigidity pullback requires. -/
module
public import GeneralMultibrot.ActualAKLSKingAllReturnBounds
public import GeneralMultibrot.ActualAKLSFavoriteOuterBound
public import GeneralMultibrot.ActualAKLSFavoriteCastleBound
public import GeneralMultibrot.ActualAKLSGoodChildModPropagation

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualAKLSPhysicalNestData GeneralMultibrot.ActualAKLSKingAllReturnBounds
open GeneralMultibrot.ActualAKLSFavoriteOuterBound GeneralMultibrot.ActualAKLSFavoriteCastleBound
open GeneralMultibrot.ActualAKLSGoodChildModPropagation GeneralMultibrot.ActualAKLSReturnModulusBounds
open GeneralMultibrot.ActualAKLSFavoriteCascadeOrder GeneralMultibrot.ActualKLKingChildOrder
open GeneralMultibrot.ActualKLKingBuffers GeneralMultibrot.ActualKLRingModuli
open GeneralMultibrot.ActualKLBaseLandingExtension
open GeneralMultibrot.ActualPrimitiveNestCutAvoidance
namespace GeneralMultibrot.ActualAKLSFavoriteModTransfer
set_option maxHeartbeats 8000000

/-- A genuine actual favorite nest receives uniformly positive
first-child physical moduli at every sufficiently deep level,
from a genuine actual literal KL dynasty with positive moduli. -/
theorem actual_favorite_uniform_mod_from_KL_with_L {L:ℝ}(hL:1 ≤ L)
    (hψ:∀x:ℝ,‖deriv Real.smoothTransition x‖ ≤ L)
    {d:ℕ}(hd:2 ≤ d){c b:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u ≠ v)
    {R:ℝ}(hR:0 < R)(N:PhysicalKingNest hd c b R)(F:PhysicalFavoriteNest hd c b R)
    (hRec:∀m:ℕ,∃j:ℕ,0 < j∧criticalOrbit d c j∈centralPiece hd c b R m)
    {δ:ℝ}(hδ:0 < δ)
    (hMod:∀i,δ ≤ physicalMod (centralPiece hd c b R (N.depth i+1))
      (centralPiece hd c b R (N.depth i+1+(N.step i).r))):
    let Y:=centralPiece hd c b R
    ∃δ':ℝ,0 < δ'∧∃i₀:ℕ,∀i ≥ i₀,δ' ≤ physicalMod (Y (F.depth i+1)) (Y (F.depth i+1+(F.step i).r)):=by
  classical
  let Y:=centralPiece hd c b R
  let K:=16*L^2
  let Kret:=K^3*(d:ℝ)
  let δ₀:=δ/Kret^2
  let μ(i:ℕ):ℝ:=physicalMod (Y (F.depth i+1)) (Y (F.depth i+1+(F.step i).r))
  have hLpos:0 < L:=lt_of_lt_of_le zero_lt_one hL
  have hdR:0 < (d:ℝ):=by exact_mod_cast (show 0 < d by omega)
  have hd₁:1 ≤ (d:ℝ):=by exact_mod_cast (show 1 ≤ d by omega)
  have hK:0 < K:=by dsimp [K];positivity
  have hK₁:1 ≤ K:=by dsimp [K];nlinarith [sq_nonneg (L-1),hL]
  have hKd:1 ≤ K*(d:ℝ):=by nlinarith [mul_nonneg (sub_nonneg.mpr hK₁) (sub_nonneg.mpr hd₁)]
  have hδ₀:0 < δ₀:=by dsimp [δ₀,Kret];positivity
  have hAll:=actual_KL_all_return_control_with_L hL hψ hd hc hb hDiv hR N hδ hMod
  have hAllW(i:ℕ):AllReturnModGE hd c b R (N.depth i+1+(N.step i).r) δ₀:=(hAll i).1
  have hAllA(i:ℕ):AllReturnModGE hd c b R (N.depth (i+1)+1) δ₀:=(hAll i).2
  have hAllV(i:ℕ)(hi:0 < i):AllReturnModGE hd c b R (N.depth i+1) δ₀:=by
    simpa only [show i-1+1=i by omega] using hAllA (i-1)
  have hNi(i:ℕ):N.depth i < N.depth (i+1):=by have:= (N.step i).depth;have:= (N.step i).hr;omega
  have hFi(i:ℕ):F.depth i < F.depth (i+1):=by have:= (F.step i).depth;have:= (F.step i).hr;have:= (F.step i).hrt;omega
  have hNmono:Monotone N.depth:=monotone_nat_of_le_succ fun i=>(hNi i).le
  have hFI(i:ℕ):i ≤ F.depth i:=by
    induction i with
    | zero=>omega
    | succ i ih=>have h:=hFi i;omega
  have hNI(i:ℕ):i ≤ N.depth i:=by
    induction i with
    | zero=>omega
    | succ i ih=>have h:=hNi i;omega
  have anti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  have hμPos(i:ℕ):0 < μ i:=by
    let T:=F.step i
    obtain ⟨L0,hV,hU,_,_,_,_,_,_⟩:=actual_primitive_central_first_return_branch hd T.hr hc hb hR (F.shield i) T.first T.firstMin
    have hU':L0.U=Y (F.depth i+1+T.r):=hU
    have hV':L0.V=Y (F.depth i+1):=hV
    have hNest:closure (Y (F.depth i+1+T.r))⊆Y (F.depth i+1):=by rw [←hU',←hV'];exact L0.closureIn
    exact physicalMod_pos (actual_central_piece_jordan hd hc hb hDiv hR _)
      (actual_central_piece_jordan hd hc hb hDiv hR _) (by simpa [T] using hNest)
  have hProp(i:ℕ):μ i ≤ K*(d:ℝ)*μ (i+1):=by
    let T:=F.step i
    let T':=F.step (i+1)
    have H:=actual_good_child_mod_propagates_with_L hLpos hψ hd T.hr T.hrt T'.hr hc hb hDiv hR (F.shield i)
      T.first T.firstMin T.good T.diagonal
      (by simpa [T.depth,Nat.add_assoc,Nat.add_comm T.t 1] using T'.first)
      (by simpa [T.depth,Nat.add_assoc,Nat.add_comm T.t 1] using T'.firstMin)
    have hDep:F.depth (i+1)=F.depth i+T.t:=by simpa [T] using T.depth
    have hDep1:F.depth (i+1)+1=F.depth i+1+T.t:=by omega
    change physicalMod (Y (F.depth i+1)) (Y (F.depth i+1+T.r)) ≤
      K*(d:ℝ)*physicalMod (Y (F.depth (i+1)+1)) (Y (F.depth (i+1)+1+T'.r))
    rw [hDep1]
    simpa [Y,K] using H
  let i₀:=N.depth 1+2
  have hEither(i:ℕ)(hi:i₀ ≤ i):δ₀ ≤ K^3*(d:ℝ)^2*μ i∨δ₀ ≤ K^3*(d:ℝ)^2*μ (i+1):=by
    have hq1:N.depth 1 ≤ F.depth i:=by
      have hh:=hFI i
      dsimp [i₀] at hi
      omega
    have hi1:0 < i:=by dsimp [i₀] at hi;omega
    let q:=F.depth i
    let ex:Prop:=∃j:ℕ,q < N.depth j
    have hEx:ex:=⟨q+1,lt_of_lt_of_le (by omega) (hNI (q+1))⟩
    let j':=Nat.find hEx
    have hj':q < N.depth j':=Nat.find_spec hEx
    have hj'2:1 < j':=by
      by_contra! hn
      exact (not_le_of_gt hj') ((hNmono hn).trans hq1)
    let j:=j'-1
    have hj:0 < j:=by dsimp [j];omega
    have hjE:j+1=j':=by dsimp [j];omega
    have hLo:N.depth j ≤ q:=by
      by_contra! h
      exact (not_le_of_gt (show j < j' by dsimp [j];omega)) (Nat.find_min' hEx h)
    have hHi:q < N.depth (j+1):=by rw [hjE];exact hj'
    let n:=N.depth j
    let T:=N.step j
    let r:=T.r
    let k:=T.k
    let t:=T.t
    let S:=F.step i
    let S':=F.step (i+1)
    let v:=n+1
    let w:=v+r
    let u:=v+r*k
    have hDepthA:N.depth (j+1)=n+r+t:=T.depth
    have hFirstPrev:=F.step (i-1)
    have hIndex:i-1+1=i:=by omega
    have hFavPrev:criticalOrbit d c hFirstPrev.t∈Y (F.depth (i-1)+1):=
      anti (by omega) hFirstPrev.good
    have hqDepth:q+1=(F.depth (i-1)+1)+hFirstPrev.t:=by
      have H:=hFirstPrev.depth
      have H1:=congrArg F.depth hIndex
      dsimp [q]
      omega
    have hNoBand:=actual_favorite_depth_avoids_KL_cascade hd (show 0 < r by have:=T.hr;omega)
      hc hb hR (N.shield j) T.first T.firstMin T.hk T.before
      hFirstPrev.hr hFirstPrev.hrt hqDepth hFirstPrev.first hFirstPrev.firstMin hFavPrev hFirstPrev.diagonal
    have hWC:AllReturnModGE hd c b R w δ₀:=hAllW j
    have hVC:AllReturnModGE hd c b R v δ₀:=hAllV j hj
    have hAC:AllReturnModGE hd c b R (n+1+r+t) δ₀:=by
      simpa [hDepthA,n,Nat.add_assoc,Nat.add_comm (r+t) 1] using hAllA j
    have hRetNext:criticalOrbit d c S'.r∈Y (q+1+S.t):=by
      simpa [Y,q,S.depth,Nat.add_assoc,Nat.add_comm S.t 1] using S'.first
    have hFirstNext(l:ℕ)(hl:0 < l)(hlr:l < S'.r):criticalOrbit d c l∉Y (q+1+S.t):=by
      simpa [Y,q,S.depth,Nat.add_assoc,Nat.add_comm S.t 1] using S'.firstMin l hl hlr
    have hMuNext:μ (i+1)=physicalMod (Y (q+1+S.t)) (Y (q+1+S.t+S'.r)):=by
      change physicalMod (Y (F.depth (i+1)+1)) (Y (F.depth (i+1)+1+S'.r))=_
      have hEQ:F.depth (i+1)+1=q+1+S.t:=by have h:=S.depth;dsimp [q];omega
      rw [hEQ]
    by_cases ho:q+1 < w
    · right
      have H:=actual_favorite_outer_mod_bound_with_L hL hψ hd (show 0 < r by have:=T.hr;omega)
        S.hr S.hrt S'.hr hc hb hDiv hR (N.shield j) (F.shield i) (by omega) ho.le
        T.first T.firstMin S.first S.firstMin S.good S.diagonal hRetNext hFirstNext hVC hWC
      rw [hMuNext]
      exact H
    · have hDeep:u < q+1:=by by_contra! hn;exact hNoBand ⟨le_of_not_gt ho,hn⟩
      by_cases hk1:k=1
      · right
        have hOrder:=actual_king_first_or_second_child hd T.hr hc hb hR (N.shield j) T.first T.firstMin T.hk T.ht T.before T.exitW T.later T.hit
        have hFirstW:∀i:ℕ,0 < i→i < t→criticalOrbit d c i∉Y w:=by
          rcases hOrder with ⟨_,h⟩|⟨h,_⟩
          · exact h
          · omega
        have hSh:=actual_kl_cascade_shields hd (show 0 < r by have:=T.hr;omega) hc hb hR
          (N.shield j) T.first T.firstMin T.before 1 (by have:=T.hk;omega)
        have H:=actual_favorite_outer_mod_bound_with_L hL hψ hd (show 0 < t by have:=T.ht;omega)
          S.hr S.hrt S'.hr hc hb hDiv hR (n:=n+r)
          (by simpa [mul_one] using hSh) (F.shield i) (by omega) (by omega)
          (by simpa [w,v,Nat.add_assoc,Nat.add_comm r 1] using T.hit)
          (by simpa [w,v,Nat.add_assoc,Nat.add_comm r 1] using hFirstW)
          S.first S.firstMin S.good S.diagonal hRetNext hFirstNext
          (by simpa [w,v,Nat.add_assoc,Nat.add_comm r 1] using hWC)
          (by simpa [w,v,Nat.add_assoc,Nat.add_comm r 1] using hAC)
        rw [hMuNext]
        exact H
      · left
        have hk2:1 < k:=by have:=T.hk;omega
        let exU:=hRec u
        let s:=Nat.find exU
        have hs:0 < s:=(Nat.find_spec exU).1
        have hRetU:criticalOrbit d c s∈Y u:=(Nat.find_spec exU).2
        have hFirstU(l:ℕ)(hl:0 < l)(hls:l < s):criticalOrbit d c l∉Y u:=
          fun h=>(not_le_of_gt hls) (Nat.find_min' exU ⟨hl,h⟩)
        have H:=actual_favorite_castle_mod_bound_with_L hLpos hψ hd T.hr hk2 T.ht hs S.hr hc hb hDiv hR
          (N.shield j) T.first T.firstMin T.before T.exitW T.later T.hit T.diagonal hRetU hFirstU hDeep (by omega)
          S.first hWC
        have H':δ₀ ≤ K^3*(d:ℝ)*μ i:=by simpa [K,μ,Y,q] using H
        exact H'.trans (by
          calc _=1*(K^3*(d:ℝ)*μ i):=by ring
               _ ≤ (d:ℝ)*(K^3*(d:ℝ)*μ i):=mul_le_mul_of_nonneg_right hd₁ (by have hp := (hμPos i).le; positivity)
               _=_:=by ring)
  let δ':=δ₀/(K^4*(d:ℝ)^3)
  have hδ':0 < δ':=by dsimp [δ'];positivity
  refine ⟨δ',hδ',i₀+1,?_⟩
  intro i hi
  have ih:i₀ ≤ i-1:=by omega
  have hiEq:i-1+1=i:=by omega
  have hB:=hEither (i-1) ih
  apply (div_le_iff₀ (by positivity:0 < K^4*(d:ℝ)^3)).2
  rcases hB with h|h
  · have H:=hProp (i-1)
    rw [hiEq] at H
    calc
      _ ≤ K^3*(d:ℝ)^2*μ (i-1):=h
      _ ≤ (K^3*(d:ℝ)^2)*(K*(d:ℝ)*μ i):=mul_le_mul_of_nonneg_left H (by positivity)
      _=_:=by ring
  · rw [hiEq] at h
    exact h.trans (by
      calc _=1*(K^3*(d:ℝ)^2*μ i):=by ring
           _ ≤ (K*(d:ℝ))*(K^3*(d:ℝ)^2*μ i):=mul_le_mul_of_nonneg_right hKd (by have hp := (hμPos i).le; positivity)
           _=_:=by ring)

end GeneralMultibrot.ActualAKLSFavoriteModTransfer
