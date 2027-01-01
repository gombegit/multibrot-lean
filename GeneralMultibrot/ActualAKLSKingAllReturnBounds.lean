/- Uniform lower modulus for ALL true return domains to each
first kid W and next literal KL king A. Applies our actual AKLS
child-return estimate twice, with the checked exact first/second
child order of the king. -/
module
public import GeneralMultibrot.ActualAKLSPhysicalNestData
public import GeneralMultibrot.ActualAKLSReturnModulusBounds
public import GeneralMultibrot.ActualKLKingBuffers

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction
open GeneralMultibrot.ActualKLRingModuli GeneralMultibrot.ActualKLBaseLandingExtension
open GeneralMultibrot.ActualAKLSReturnModulusBounds GeneralMultibrot.ActualAKLSPhysicalNestData
open GeneralMultibrot.ActualKLKingChildOrder GeneralMultibrot.ActualKLKingBuffers
open GeneralMultibrot.ActualPrimitiveSmallCap GeneralMultibrot.ActualPuzzlePullbackRecurrence
namespace GeneralMultibrot.ActualAKLSKingAllReturnBounds
set_option maxHeartbeats 6000000

theorem all_return_mod_mono {d:ℕ}{hd:2≤d}{c b:ℂ}{R:ℝ}{v:ℕ}{δ δ':ℝ}
    (h:AllReturnModGE hd c b R v δ)(hle:δ'≤δ):AllReturnModGE hd c b R v δ':=
  fun a s hs ha hRet hBefore=>hle.trans (h a s hs ha hRet hBefore)

/-- Each first child W and next king A controls all true return
moduli with a single fixed factor of the uniform KL bound. -/
theorem actual_KL_all_return_control_with_L {L:ℝ}(hL:1≤L)
    (hψ:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    {d:ℕ}(hd:2≤d){c b:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    {R:ℝ}(hR:0<R)(N:PhysicalKingNest hd c b R){δ:ℝ}(hδ:0<δ)
    (hMod:∀i,δ≤physicalMod (centralPiece hd c b R (N.depth i+1))
      (centralPiece hd c b R (N.depth i+1+(N.step i).r))):
    let K:=((16*L^2)^3*(d:ℝ))
    ∀i,AllReturnModGE hd c b R (N.depth i+1+(N.step i).r) (δ/K^2)∧
      AllReturnModGE hd c b R (N.depth (i+1)+1) (δ/K^2):=by
  let K:=((16*L^2)^3*(d:ℝ))
  have hLpos:0<L:=lt_of_lt_of_le zero_lt_one hL
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hK:0<K:=by dsimp [K];positivity
  have hK1:1≤K:=by
    have hd2:2≤(d:ℝ):=by exact_mod_cast hd
    have hL2:1≤L^2:=by nlinarith
    have H:1≤(16*L^2):=by linarith
    have H3:1≤(16*L^2)^3:=by simpa only [one_pow] using pow_le_pow_left₀ (show 0≤(1:ℝ) by norm_num) H 3
    dsimp [K]
    nlinarith [mul_nonneg (sub_nonneg.mpr H3) (sub_nonneg.mpr (show 1≤(d:ℝ) by linarith))]
  change ∀i:ℕ,AllReturnModGE hd c b R (N.depth i+1+(N.step i).r) (δ/K^2)∧
      AllReturnModGE hd c b R (N.depth (i+1)+1) (δ/K^2)
  intro i
  let n:=N.depth i
  let T:=N.step i
  let r:=T.r
  let k:=T.k
  let t:=T.t
  let w:=n+1+r
  have hr:0<r:=by have:=T.hr;omega
  have ht:0<t:=by have:=T.ht;have:=T.hk;omega
  have hAnti:=actual_fixed_central_piece_antitone hd hc.1 hb hR
  have hDiagV(j:ℕ)(hj:0<j)(hjr:j<r):criticalOrbit d c j∉centralPiece hd c b R (n+1+r-j):=
    fun e=>T.firstMin j hj hjr (hAnti (by omega) e)
  have hW:AllReturnModGE hd c b R w (δ/K):=
    actual_all_return_mod_from_parent_with_L hLpos hψ hd hr hr hc hb hDiv hR (N.shield i)
      T.first T.firstMin T.first hDiagV (hMod i)
  have hRel:δ/K^2≤δ/K:=by
    apply div_le_div_of_nonneg_left hδ.le hK
    nlinarith [mul_nonneg (sub_nonneg.mpr hK1) hK.le]
  have hWweak:AllReturnModGE hd c b R w (δ/K^2):=all_return_mod_mono hW hRel
  have hShieldW:=actual_kl_cascade_shields hd hr hc hb hR (N.shield i) T.first T.firstMin T.before 1 (by have:=T.hk;omega)
  have hShieldW':Disjoint (closure (centralPiece hd c b R ((n+r)+1)))
      (completeRaySet hd c (pulledPhases d (n+r) (actualLandedPhases d hd c b))):=by simpa [mul_one] using hShieldW
  have hOrd:=actual_king_first_or_second_child hd T.hr hc hb hR (N.shield i)
    T.first T.firstMin T.hk T.ht T.before T.exitW T.later T.hit
  have ex:∃s:ℕ,0<s∧criticalOrbit d c s∈centralPiece hd c b R w∧
    ∀j:ℕ,0 < j → j < s → criticalOrbit d c j∉centralPiece hd c b R w:=by
    rcases hOrd with ⟨hk1,hFirst⟩|⟨_,hRetW,hFirstW,_,_,_,_⟩
    · exact ⟨t,ht,T.hit,hFirst⟩
    · exact ⟨r,hr,hRetW,hFirstW⟩
  obtain ⟨s,hs,hRetW,hFirstW⟩:=ex
  have h0W:(0:ℂ)∈centralPiece hd c b R w:=(actual_central_piece_base_properties (l:=w) hd hc hb hR).2.2.2.2
  have hFirstMod:δ/K≤physicalMod (centralPiece hd c b R w) (centralPiece hd c b R (w+s)):=by
    have he:centralPiece hd c b R (w+s)=connectedComponentIn (((criticalIter d c)^[s])⁻¹'
        centralPiece hd c b R w) 0:=(actual_inverse_central_piece_at_depth hd hc hb 0 hRetW).symm
    rw [he]
    exact hW 0 s hs h0W hRetW hFirstW
  have hA:=actual_all_return_mod_from_parent_with_L hLpos hψ hd hs ht hc hb hDiv hR (n:=n+r) hShieldW'
    (by simpa [w,Nat.add_assoc,Nat.add_comm r 1] using hRetW)
    (by simpa [w,Nat.add_assoc,Nat.add_comm r 1] using hFirstW)
    (by simpa [w,Nat.add_assoc,Nat.add_comm r 1] using T.hit)
    (by simpa [w,Nat.add_assoc,Nat.add_comm r 1] using T.diagonal)
    (by simpa [w,Nat.add_assoc,Nat.add_comm r 1] using hFirstMod)
  have hEq:δ/K/K=δ/K^2:=by rw [pow_two];ring
  rw [hEq] at hA
  refine ⟨hWweak,?_⟩
  have hDep:N.depth (i+1)+1=n+r+1+t:=by
    have he:=T.depth
    dsimp [n,r,t]
    omega
  rw [hDep]
  exact hA

end GeneralMultibrot.ActualAKLSKingAllReturnBounds
