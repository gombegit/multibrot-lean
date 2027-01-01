/-  Actual finite-depth recursive physical filling of the Side
pieces. This is a backward induction on the finite horizon,
using the literal child residue charts, with one uniform local K.
Every earlier local piece comparison survives exactly on its
entire open physical region. -/
module
public import GeneralMultibrot.ActualB14SideActualFillStep
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 5700000
variable {d:ℕ}{hd:2≤d}{a b:ℂ}{p:ℕ→ℕ}{l Bnd:ℕ}{r Λ R C δ K:ℝ}
    (Com:ActualSideCombinatorics p l Bnd δ)(S:ActualSideMetrics hd a p l r Λ R C δ)(T:ActualSideMetrics hd b p l r Λ R C δ)
    (hΛ:1≤Λ)(N:ℕ)

structure ActualPerPieceFamily where
  mid:∀(j:ℕ),j<N→∀(i:ℕ)(hi:i<p (l*j)),ActualRoundLocalMap
    (actual_side_middle_round_atlas S hΛ j i hi) (actual_side_middle_round_atlas T hΛ j i hi) K
  last:∀(i:ℕ)(hi:i<p (l*N)),ActualRoundLocalMap
    (actual_side_last_round_atlas S hΛ N i hi) (actual_side_last_round_atlas T hΛ N i hi) K

def finalMarkChartMap (k:ℕ)(hk:k<p (l*N+1)) (z:ℂ):ℂ:=
  (sideNormalizer (actualSideMark d b k) (T.ρ N k) (T.ρ_pos N k hk)).symm
    (sideNormalizer (actualSideMark d a k) (S.ρ N k) (S.ρ_pos N k hk) z)

structure ActualFilledAt (F:ActualPerPieceFamily S T hΛ N (K:=K))(j i:ℕ) where
  G:FilledPhysicalSideMap (S.χ j i) (T.χ j i) r Λ K
  midEq:∀t, j≤t→∀ht:t<N,∀k,∀hk:k<p (l*t),k%p (l*j)=i→
    EqOn G.H (F.mid t ht k hk).D.H (F.mid t ht k hk).A.O
  lastEq:∀k,∀hk:k<p (l*N),k%p (l*j)=i→
    EqOn G.H (F.last k hk).D.H (F.last k hk).A.O
  radialEq:∀t,j≤t→t≤N→∀k,∀hk:k<p (l*t),k%p (l*j)=i→
    ∀z,1≤Λ*‖S.χ t k z‖→‖S.χ t k z‖≤1→G.H z=(T.χ t k).symm (S.χ t k z)
  finalEq:∀k,∀hk:k<p (l*N+1),k%p (l*j)=i→
    EqOn G.H (finalMarkChartMap S T N k hk) (closedBall (actualSideMark d a k) (S.ρ N k))

lemma actual_final_mark_chart_ball {k:ℕ}(hk:k<p (l*N+1)):
    {z:ℂ|‖sideNormalizer (actualSideMark d a k) (S.ρ N k) (S.ρ_pos N k hk) z‖<1}=
      ball (actualSideMark d a k) (S.ρ N k):=by
  ext z
  change ‖sideNormalizer (actualSideMark d a k) (S.ρ N k) (S.ρ_pos N k hk) z‖<1↔dist z (actualSideMark d a k)<S.ρ N k
  rw[side_normalizer_formula,norm_mul,norm_inv,norm_real,Real.norm_of_nonneg (S.ρ_pos N k hk).le,
    inv_mul_eq_div,div_lt_iff₀ (S.ρ_pos N k hk),one_mul,dist_eq_norm]

/-- Actual final mark affine mapping extends to its closed ball,
so terminal ray endpoints at the rim are preserved as well. -/
theorem actual_final_closed_ball_mapping (hr:1<r)(hΛ':r≤Λ)(hK:2≤K)
    (F:ActualPerPieceFamily S T hΛ N (K:=K))(i:ℕ)(hi:i<p (l*N)):
    Nonempty (ActualFilledAt S T hΛ N F N i):=by
  let D:=F.last i hi
  obtain ⟨G,hG,_,hChild⟩:=actual_side_last_fill_step S T hr hΛ' hK N i hi D
  refine ⟨⟨G,?_,?_,?_,?_⟩⟩
  · intro t ht htn;omega
  · intro k hk he
    rw[Nat.mod_eq_of_lt hk] at he
    subst k;exact hG
  · intro t ht htn k hk he z hz hz'
    have heT:t=N:=le_antisymm htn ht
    subst t;rw[Nat.mod_eq_of_lt hk] at he;subst k
    exact G.out z hz
  · intro k hk he
    let q:SideLastIndex p l N i:=⟨⟨k,hk⟩,he⟩
    have hBall:EqOn G.H (finalMarkChartMap S T N k hk) (ball (actualSideMark d a k) (S.ρ N k)):=by
      have h:=hChild q
      change EqOn G.H (finalMarkChartMap S T N k hk)
        {z:ℂ|‖sideNormalizer (actualSideMark d a k) (S.ρ N k) (S.ρ_pos N k hk) z‖<1} at h
      rwa[actual_final_mark_chart_ball S N hk] at h
    have hCont:Continuous (finalMarkChartMap S T N k hk):=
      (sideNormalizer _ _ (T.ρ_pos N k hk)).symm.continuous.comp (sideNormalizer _ _ (S.ρ_pos N k hk)).continuous
    have hC:=hBall.closure G.H.continuous hCont
    simpa only[closure_ball (actualSideMark d a k) (S.ρ_pos N k hk).ne'] using hC

include Com in
/-- Fill one predecessor from all of its true physical child
maps, using nested containment to preserve distant descendants. -/
theorem actual_filled_predecessor (hr:1<r)(hΛ':r≤Λ)(hK:2≤K)
    (F:ActualPerPieceFamily S T hΛ N (K:=K))(j:ℕ)(hj:j<N)(i:ℕ)(hi:i<p (l*j))
    (Child:∀k,∀hk:k<p (l*(j+1)),Nonempty (ActualFilledAt S T hΛ N F (j+1) k)):
    Nonempty (ActualFilledAt S T hΛ N F j i):=by
  classical
  let C:∀k:SideMiddleIndex p l j i,ActualFilledAt S T hΛ N F (j+1) (sideMidIndexVal k):=
    fun k=>Classical.choice (Child _ k.1.2)
  let D:=F.mid j hj i hi
  obtain ⟨G,hG,_,hChild⟩:=actual_side_middle_fill_step S T hr hΛ' hK j i hi D (fun k=>(C k).G)
  refine ⟨⟨G,?_,?_,?_,?_⟩⟩
  · intro t hjt ht k hk he
    by_cases htj:t=j
    · subst t
      rw[Nat.mod_eq_of_lt hk] at he;subst k;exact hG
    have hjt':j<t:=lt_of_le_of_ne hjt (Ne.symm htj)
    let q:=k%p (l*(j+1))
    have hq:q<p (l*(j+1)):=Nat.mod_lt _ (side_period_pos Com _)
    have hqres:q%p (l*j)=i:=by
      change (k%p (l*(j+1)))%p (l*j)=i
      rw[Nat.mod_mod_of_dvd _ (actual_side_period_divides Com (Nat.mul_le_mul_left l (Nat.le_succ j))),he]
    let idx:SideMiddleIndex p l j i:=⟨⟨q,hq⟩,hqres⟩
    have hEq:EqOn (C idx).G.H (F.mid t ht k hk).D.H (F.mid t ht k hk).A.O:=
      (C idx).midEq t hjt' ht k hk rfl
    intro z hz
    have hReg:z∈actualSideChartChildPiece p l S.χ r Λ t k:=by
      have he':(F.mid t ht k hk).A.O=actualSideChartChildPiece p l S.χ r Λ t k:=
        (F.mid t ht k hk).regA.trans (actual_side_middle_round_atlas_domain S hΛ t k hk)
      exact he' ▸ hz
    have hIn:=actual_side_descendant_piece_inside_child Com S hr hΛ' hjt' hk hReg
    exact (hChild idx hIn).trans (hEq hz)
  · intro k hk he
    let q:=k%p (l*(j+1))
    have hq:q<p (l*(j+1)):=Nat.mod_lt _ (side_period_pos Com _)
    have hqres:q%p (l*j)=i:=by
      change (k%p (l*(j+1)))%p (l*j)=i
      rw[Nat.mod_mod_of_dvd _ (actual_side_period_divides Com (Nat.mul_le_mul_left l (Nat.le_succ j))),he]
    let idx:SideMiddleIndex p l j i:=⟨⟨q,hq⟩,hqres⟩
    have hEq:EqOn (C idx).G.H (F.last k hk).D.H (F.last k hk).A.O:=(C idx).lastEq k hk rfl
    intro z hz
    have hReg:z∈actualSideChartLastPiece d a p l S.χ S.ρ r Λ N k:=by
      have he':(F.last k hk).A.O=actualSideChartLastPiece d a p l S.χ S.ρ r Λ N k:=
        (F.last k hk).regA.trans (actual_side_last_round_atlas_domain S hΛ N k hk)
      exact he' ▸ hz
    have hIn:=actual_side_descendant_last_inside_child Com S hr hΛ' hj hk hReg
    exact (hChild idx hIn).trans (hEq hz)
  · intro t hjt htN k hk he z hz hz'
    by_cases htj:t=j
    · subst t;rw[Nat.mod_eq_of_lt hk] at he;subst k;exact G.out z hz
    have hjt':j<t:=lt_of_le_of_ne hjt (Ne.symm htj)
    let q:=k%p (l*(j+1))
    have hq:q<p (l*(j+1)):=Nat.mod_lt _ (side_period_pos Com _)
    have hqres:q%p (l*j)=i:=by
      change (k%p (l*(j+1)))%p (l*j)=i
      rw[Nat.mod_mod_of_dvd _ (actual_side_period_divides Com (Nat.mul_le_mul_left l (Nat.le_succ j))),he]
    let idx:SideMiddleIndex p l j i:=⟨⟨q,hq⟩,hqres⟩
    have hEq: G.H z=(C idx).G.H z:=by
      by_cases ht1:t=j+1
      · subst t
        have hDisk:‖S.χ (j+1) q z‖≤1:=by simpa only[q,Nat.mod_eq_of_lt hk] using hz'
        have hCl:closure {z:ℂ|‖S.χ (j+1) q z‖<1}={z:ℂ|‖S.χ (j+1) q z‖≤1}:=by
          let χ:=S.χ (j+1) q
          have hOpen:{z:ℂ|‖χ z‖<1}=χ.symm '' ball 0 1:=by ext z;rw[←χ.symm.preimage_symm];exact mem_ball_zero_iff.symm
          have hClosed:{z:ℂ|‖χ z‖≤1}=χ.symm '' closedBall 0 1:=by ext z;rw[←χ.symm.preimage_symm];exact mem_closedBall_zero_iff.symm
          rw[hOpen,hClosed,←χ.symm.image_closure,closure_ball (0:ℂ) one_ne_zero]
        exact ((hChild idx).closure G.H.continuous (C idx).G.H.continuous) (hCl.symm ▸ hDisk)
      · have ht1':j+1<t:=lt_of_le_of_ne hjt' (Ne.symm ht1)
        exact hChild idx (actual_side_ancestor_from_unscaled Com S hr hΛ' ht1' hk (hz'.trans_lt hr))
    exact hEq.trans ((C idx).radialEq t hjt' htN k hk rfl z hz hz')
  · intro k hk he
    let q:=k%p (l*(j+1))
    have hq:q<p (l*(j+1)):=Nat.mod_lt _ (side_period_pos Com _)
    have hqres:q%p (l*j)=i:=by
      change (k%p (l*(j+1)))%p (l*j)=i
      rw[Nat.mod_mod_of_dvd _ (actual_side_period_divides Com (Nat.mul_le_mul_left l (Nat.le_succ j))),he]
    let idx:SideMiddleIndex p l j i:=⟨⟨q,hq⟩,hqres⟩
    have hEq:= (C idx).finalEq k hk rfl
    intro z hz
    have hρ:=S.ρ_pos N k hk
    have hdisk:‖z-actualSideMark d a k‖<r*S.ρ N k:=
      (by simpa only[dist_eq_norm] using mem_closedBall.1 hz : ‖z-actualSideMark d a k‖≤S.ρ N k).trans_lt (lt_mul_of_one_lt_left hρ hr)
    have hNest:=S.ρ_nest N k hk z hdisk
    have hSmall:Λ*‖S.χ N (k%p (l*N)) z‖<r:=hNest.trans_lt (by
      have hr':1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
      exact hr'.trans hr)
    have hIn:=actual_side_ancestor_disk_containment Com S hr hΛ' (j+1) N hj (k%p (l*N))
      (Nat.mod_lt _ (side_period_pos Com _)) hSmall
    rw[Nat.mod_mod_of_dvd _ (actual_side_period_divides Com (Nat.mul_le_mul_left l hj))] at hIn
    exact (hChild idx hIn).trans (hEq hz)

include Com in
/-- Backward finite induction, with actual maps at every physical
bush on the way up; K remains the same. -/
theorem actual_fill_all_side_levels (hr:1<r)(hΛ':r≤Λ)(hK:2≤K)
    (F:ActualPerPieceFamily S T hΛ N (K:=K)):
    ∀j≤N,∀i<p (l*j),Nonempty (ActualFilledAt S T hΛ N F j i):=by
  have hBack(t:ℕ)(ht:t≤N):∀i<p (l*(N-t)),Nonempty (ActualFilledAt S T hΛ N F (N-t) i):=by
    induction t with
    | zero=>simp only[Nat.sub_zero];exact fun i hi=>actual_final_closed_ball_mapping S T hΛ N hr hΛ' hK F i hi
    | succ t ih=>
      intro i hi
      have hEq:N-(t+1)+1=N-t:=by omega
      apply actual_filled_predecessor Com S T hΛ N hr hΛ' hK F (N-(t+1)) (by omega) i hi
      rw[hEq]
      exact ih (by omega)
  intro j hj i hi
  have hEq:N-(N-j)=j:=by omega
  exact hEq ▸ hBack (N-j) (by omega) i (hEq.symm ▸ hi)

end GeneralMultibrot.ActualB14PieceQc
