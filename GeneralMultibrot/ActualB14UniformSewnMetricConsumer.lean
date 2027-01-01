/-  End-to-end geometric sewing consumer: one fixed exterior
root plus uniformly bounded actual per-piece relative maps
produce uniform metric Eaux comparisons for every finite horizon. -/
module
public import GeneralMultibrot.ActualB14RootExteriorSewing
public import GeneralMultibrot.ActualB14RootFixedExteriorComparison
public import GeneralMultibrot.ActualB14SewnSidePathInduction
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 5900000
variable {d:ℕ}{hd:2≤d}{a b:ℂ}{p:ℕ→ℕ}{l Bnd:ℕ}{r Λ R C δ K:ℝ}
    (B:ActualSideCombinatorics p l Bnd δ)(S:ActualGeneralSide hd a p l r Λ R C δ)(T:ActualGeneralSide hd b p l r Λ R C δ)

def ActualSideAllPieceClasses (hΛ:1≤Λ)(K:ℝ):Prop:=∀N:ℕ,
    ∃F:ActualPerPieceFamily S.toActualSideMetrics T.toActualSideMetrics hΛ N (K:=K),
      (∀(j:ℕ)(hj:j<N)(i:ℕ)(hi:i<p (l*j))(k:SideMiddleIndex p l j i),
        Lnd (finitePostcritical d b (p (l*N+1)))ᶜ ((F.mid j hj i hi).D.H∘S.τ j (sideMidIndexVal k)) (T.τ j (sideMidIndexVal k)))∧
      ∀(i:ℕ)(hi:i<p (l*N))(k:SideLastIndex p l N i),
        Lnd (finitePostcritical d b (p (l*N+1)))ᶜ ((F.last i hi).D.H∘S.σ N (sideLastIndexVal k)) (T.σ N (sideLastIndexVal k))

def ActualSharedTau {c:ℂ}(U:ActualGeneralSide hd c p l r Λ R C δ):Prop:=
    ∀j k,k<p (l*(j+1)+1)→U.τ j k=U.τ j (k%p (l*(j+1)))

include B in
theorem actual_uniform_metric_sewn_from_piece_classes
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)(hr:1<r)(hΛ:r≤Λ)(hK:2≤K)
    (Root:ActualFixedRootExterior S T)
    (hPieces:ActualSideAllPieceClasses S T (hr.le.trans hΛ) K)
    (hShareA:ActualSharedTau S)(hShareB:ActualSharedTau T):
    ActualUniformMetricReferenceComparison S T:=by
  let K':ℝ:=max K Root.β.K
  refine ⟨K',le_trans (by norm_num:1≤(2:ℝ)) (hK.trans (le_max_left _ _)),?_⟩
  intro N
  obtain ⟨F,hMid,hLast⟩:=hPieces N
  classical
  let I:=Fin (p 0)
  have hFill(i:I):Nonempty (ActualFilledAt S.toActualSideMetrics T.toActualSideMetrics (hr.le.trans hΛ) N F 0 i.val):=
    actual_fill_all_side_levels B S.toActualSideMetrics T.toActualSideMetrics (hr.le.trans hΛ) N hr hΛ hK F
      0 (Nat.zero_le _) i.val (by simpa only[Nat.mul_zero] using i.isLt)
  let G:=fun i:I=>Classical.choice (hFill i)
  let rootIdx:=fun k:ℕ=>(⟨k%p 0,Nat.mod_lt _ B.root⟩:I)
  have hMod(k:ℕ):k%p (l*0)=(rootIdx k).val:=by simp only[rootIdx,Nat.mul_zero]
  obtain ⟨J,β,hJ,hJBound,hJin,hJext,hJseam⟩:=actual_root_sew_uniform_many
    (fun i:I=>S.χ 0 i.val) (fun i:I=>T.χ 0 i.val) hr hΛ (by linarith)
    (fun i i' hne=>S.sib 0 i.val (by simpa only[Nat.mul_zero] using i.isLt)
      i'.val (by simpa only[Nat.mul_zero] using i'.isLt) (fun h=>hne (Fin.ext h)))
    (fun i i' hne=>T.sib 0 i.val (by simpa only[Nat.mul_zero] using i.isLt)
      i'.val (by simpa only[Nat.mul_zero] using i'.isLt) (fun h=>hne (Fin.ext h)))
    (fun i=>(G i).G) Root.E Root.qc
    (fun i z hz=>Root.inside i.val i.isLt z hz)
    (fun i z hz=>Root.invinside i.val i.isLt z hz)
  have hcut:1/Λ<1:=by rw[div_lt_iff₀ (zero_lt_one.trans (hr.trans_le hΛ))];simpa using hr.trans_le hΛ
  have hOuter:∀t≥δ,∀θ:ℝ,J (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ):=by
    intro t ht θ
    have hx:∀i:I,1/Λ<‖S.χ 0 i.val (directPhysicalStrip hd a (t,θ))‖:=
      fun i=>(hcut.trans hr).trans_le (actual_side_root_high_outside B S ha ht i.val i.isLt θ)
    rw[hJext hx,Root.high t ht θ]
  have hMark:∀k<p (l*N+1),J (actualSideMark d a k)=actualSideMark d b k:=by
    intro k hk
    let i:=rootIdx k
    have hG:=(G i).finalEq k hk (hMod k) (mem_closedBall_self (S.ρ_pos N k hk).le)
    have hIn:‖S.χ 0 i.val (actualSideMark d a k)‖<1:=by
      have h:=S.orb 0 k;rw[hMod k] at h
      have hl:=le_mul_of_one_le_left (norm_nonneg (S.χ 0 i.val (actualSideMark d a k))) (hr.le.trans hΛ)
      have hr':1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
      exact hl.trans_lt (h.trans_lt hr')
    rw[hJin i hIn,hG]
    simp only[finalMarkChartMap,side_normalizer_formula,side_normalizer_inverse,sub_self,mul_zero,zero_add]
  have hRoot:∀k<p (l*0+1),Lnd (finitePostcritical d b (p (l*N+1)))ᶜ (J∘S.ω 0 k) (T.ω 0 k):=by
    intro k hk
    exact ((Root.omega k hk).mono (compl_subset_compl.2 (finitePostcritical_subset_positive _ _ _))).congr
      (fun t ht=>(hJext (fun i=>hcut.trans_le (S.root_ω_outside k hk i.val i.isLt t ht))).symm) (fun t _=>rfl)
  have hRad:∀j≤N,∀i<p (l*j),EqOn (J∘physicalChartRadial (S.χ j i) Λ) (physicalChartRadial (T.χ j i) Λ) (Icc 0 1):=by
    intro j hj i hi t ht
    have hPath:=actual_chart_radial_bridge_path (S.χ j i) (hr.le.trans hΛ)
    let z:=physicalChartRadial (S.χ j i) Λ t
    have hz:=hPath.2.1 ht
    have hEq:(T.χ j i).symm (S.χ j i z)=physicalChartRadial (T.χ j i) Λ t:=by simp[z,physicalChartRadial]
    by_cases hj0:j=0
    · subst j
      let u:I:=⟨i,by simpa only[Nat.mul_zero] using hi⟩
      exact (hJseam u z (by rw[div_le_iff₀ (zero_lt_one.trans (hr.trans_le hΛ))];simpa only[mul_comm] using hz.1) hz.2).trans hEq
    · let u:=rootIdx i
      have hInside:‖S.χ 0 u.val z‖<1:=by
        have he:=actual_side_ancestor_from_unscaled B S.toActualSideMetrics hr hΛ (show 0<j by omega) hi (hz.2.trans_lt hr)
        simpa only[hMod i] using he
      exact (hJin u hInside).trans (((G u).radialEq j (Nat.zero_le _) hj i hi (hMod i) z hz.1 hz.2).trans hEq)
  have hTau:∀j<N,∀k<p (l*(j+1)+1),Lnd (finitePostcritical d b (p (l*N+1)))ᶜ (J∘S.τ j k) (T.τ j k):=by
    intro j hj k hk
    let i:=k%p (l*j)
    have hi:i<p (l*j):=Nat.mod_lt _ (side_period_pos B _)
    let q:=k%p (l*(j+1))
    have hq:q<p (l*(j+1)):=Nat.mod_lt _ (side_period_pos B _)
    have hqres:q%p (l*j)=i:=Nat.mod_mod_of_dvd _ (actual_side_period_divides B (Nat.mul_le_mul_left l (Nat.le_succ j)))
    let idx:SideMiddleIndex p l j i:=⟨⟨q,hq⟩,hqres⟩
    let M:=F.mid j hj i hi
    have hQ:=hMid j hj i hi idx
    let u:=rootIdx i
    have hG:=(G u).midEq j (Nat.zero_le _) hj i hi (hMod i)
    rw[hShareA j k hk,hShareB j k hk]
    refine hQ.congr ?_ (fun _ _=>rfl)
    intro t ht
    have hq':q<p (l*(j+1)+1):=hq.trans_le (B.mono.monotone (Nat.le_succ _))
    have hz:S.τ j q t∈actualSideChartChildPiece p l S.χ r Λ j i:=by
      have hh':=(S.τ_pth j q hq').2.1 ht
      rwa[hqres] at hh'
    have hRootIn:‖S.χ 0 u.val (S.τ j q t)‖<1:=by
      have h:=actual_side_ancestor_disk_containment B S.toActualSideMetrics hr hΛ 0 j (Nat.zero_le _) i hi hz.1
      simpa only[hMod i] using h
    have hO:(S.τ j q t)∈M.A.O:=by rw[M.regA,actual_side_middle_round_atlas_domain];exact hz
    change M.D.H (S.τ j q t)=J (S.τ j q t)
    exact (hG hO).symm.trans (hJin u hRootIn).symm
  have hSig:∀k<p (l*N+1),Lnd (finitePostcritical d b (p (l*N+1)))ᶜ (J∘S.σ N k) (T.σ N k):=by
    intro k hk
    let i:=k%p (l*N)
    have hi:i<p (l*N):=Nat.mod_lt _ (side_period_pos B _)
    let idx:SideLastIndex p l N i:=⟨⟨k,hk⟩,rfl⟩
    let M:=F.last i hi
    have hQ:=hLast i hi idx
    let u:=rootIdx i
    have hG:=(G u).lastEq i hi (hMod i)
    refine hQ.congr ?_ (fun _ _=>rfl)
    intro t ht
    have hz:S.σ N k t∈actualSideChartLastPiece d a p l S.χ S.ρ r Λ N i:=(S.σ_pth N k hk).2.1 ht
    have hRootIn:‖S.χ 0 u.val (S.σ N k t)‖<1:=by
      have h:=actual_side_ancestor_disk_containment B S.toActualSideMetrics hr hΛ 0 N (Nat.zero_le _) i hi hz.1
      simpa only[hMod i] using h
    have hO:(S.σ N k t)∈M.A.O:=by rw[M.regA,actual_side_last_round_atlas_domain];exact hz
    change M.D.H (S.σ N k t)=J (S.σ N k t)
    exact (hG hO).symm.trans (hJin u hRootIn).symm
  have hLastRad:∀k<p (l*N+1),EqOn (J∘actualSideTerminalRadius d a S.ρ N k)
      (actualSideTerminalRadius d b T.ρ N k) (Icc 0 1):=by
    intro k hk t ht
    let z:=actualSideTerminalRadius d a S.ρ N k t
    have hp:=S.ρ_pos N k hk
    have hBall:z∈closedBall (actualSideMark d a k) (S.ρ N k):=by
      rw[mem_closedBall,dist_eq_norm]
      change ‖actualSideMark d a k+(((1-t)*S.ρ N k:ℝ):ℂ)-actualSideMark d a k‖≤S.ρ N k
      rw[add_sub_cancel_left,norm_real,Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 ht.2) hp.le)]
      exact mul_le_of_le_one_left hp.le (by linarith[ht.1])
    have hNest':‖z-actualSideMark d a k‖<r*S.ρ N k:=
      (by simpa only[dist_eq_norm] using mem_closedBall.1 hBall : ‖z-actualSideMark d a k‖≤S.ρ N k).trans_lt (lt_mul_of_one_lt_left hp hr)
    have hNest:=S.ρ_nest N k hk z hNest'
    have hr':1/r<1:=by rw[div_lt_iff₀ (zero_lt_one.trans hr)];simpa
    let u:=rootIdx k
    have hInside:‖S.χ 0 u.val z‖<1:=by
      have h:=actual_side_ancestor_disk_containment B S.toActualSideMetrics hr hΛ 0 N (Nat.zero_le _) (k%p (l*N))
        (Nat.mod_lt _ (side_period_pos B _)) (hNest.trans_lt (hr'.trans hr))
      have hD:p (l*0)∣p (l*N):=actual_side_period_divides B (Nat.mul_le_mul_left l (Nat.zero_le N))
      simpa only[Nat.mod_mod_of_dvd k hD,hMod k] using h
    have h:=(G u).finalEq k hk (hMod k) hBall
    change J z=actualSideTerminalRadius d b T.ρ N k t
    rw[hJin u hInside,h]
    unfold finalMarkChartMap z actualSideTerminalRadius
    rw[side_normalizer_formula,side_normalizer_inverse,add_sub_cancel_left,Complex.ofReal_mul]
    have hρ:(S.ρ N k:ℂ)≠0:=Complex.ofReal_ne_zero.2 hp.ne'
    field_simp [hρ]
    push_cast
    ring
  refine ⟨J,β,hJ,hJBound,NoWanderingDomains.SensePreserving.of_orientationPreservingHomeo hJ.1,hOuter,hMark,?_⟩
  exact actual_sewn_side_metric_reference_induction B S T ha hb hr hΛ N J hOuter hMark hRoot hRad hTau hSig hLastRad

end GeneralMultibrot.ActualB14PieceQc
