/- Do not erase adjacent real-ray gaps. Every completed rank
cap is inverse-left-arm followed by right-arm. When two adjacent
rank marks coincide, the right-access/next-left-access difference
is still a loop at the common high base, and is retained literally.
The whole reference factorizes into the ordered product of these
loops followed by the target high arm. This is exact in the full
positive complement and transports through one comparison map by
the existing constituent cap/high-arm classes. Source only. -/
module
public import GeneralMultibrot.ActualB13SkippedSectorLiteralClassRecursion
public import GeneralMultibrot.ActualB13ReferenceArmTransport
public import GeneralMultibrot.ActualB13HighArmPath
public import GeneralMultibrot.ActualB13PhysicalCapFromRayPt
public import GeneralMultibrot.ActualB13OrderedFullPartialBridgeTransport
@[expose] public section
noncomputable section
open Filter hiding join
open Set Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
set_option maxHeartbeats 4000000

theorem actual_full_right_const {O:Set ℂ}{x y:ℂ}{g:ℝ→ℂ}(G:FullPath O x y g):
    Lnd O (join g (fun _=>y)) g:=by
  let u:ℝ→ℝ:=fun t=>min 1 (2*t)
  have hUc:Continuous u:=by dsimp[u];fun_prop
  have hUm:MapsTo u I₁ I₁:=by
    intro t ht
    exact ⟨le_min zero_le_one (by linarith[ht.1]),min_le_left _ _⟩
  let H:=fun z:ℝ×ℝ=>g ((1-z.1)*u z.2+z.1*z.2)
  have hPm:MapsTo (fun z:ℝ×ℝ=>(1-z.1)*u z.2+z.1*z.2) (I₁×ˢI₁) I₁:=by
    intro z hz
    have hh:=hUm hz.2
    constructor
    · positivity [hz.1.1,hz.1.2,hz.2.1,hh.1]
    · nlinarith[mul_nonneg (sub_nonneg.2 hz.1.2) (sub_nonneg.2 hh.2),
         mul_nonneg hz.1.1 (sub_nonneg.2 hz.2.2)]
  refine ⟨H,G.1.comp ((by dsimp[u];fun_prop):ContinuousOn
      (fun z:ℝ×ℝ=>(1-z.1)*u z.2+z.1*z.2) (I₁×ˢI₁)) hPm,
    (G.2.1.comp hPm).mono_left (prod_mono_right landed_sub),?_,?_⟩
  · intro t ht
    constructor
    · rw[show H (0,t)=g (u t) from by simp[H]]
      by_cases h:t≤1/2
      · rw[join,if_pos h,show u t=2*t from min_eq_right (by linarith)]
      · rw[join,if_neg h,show u t=1 from min_eq_left (by linarith[not_le.1 h]),G.2.2.2]
    · simp[H]
  · intro s hs
    constructor
    · simp[H,u,join,G.2.2.1]
    · norm_num[H,u,join,G.2.2.2]

theorem actual_insert_reference_gap
    {O:Set ℂ}{p x:ℂ}{r l:ℝ→ℂ}
    (R:FullPath O p x r)(L:FullPath O p x l):
    Lnd O r (join (join r (reversePath l)) l):=by
  have hCancel:=actual_full_arm_inverse_cancel L.reverse
  have hC:Lnd O (join (reversePath l) l) (fun _=>x):=by
    refine hCancel.congr ?_ (fun _ _=>rfl)
    intro t ht
    by_cases h:t≤1/2
    · simp only[join,if_pos h]
    · simp only[join,if_neg h,reversePath]
      congr 1 <;> ring
  have hA:=actual_landed_concat_assoc R L.reverse L.asLanded
  have hB:=R.refl_class.cat hC (by
    rw[R.2.2.2,join_zero]
    exact L.reverse.2.2.1.symm)
  exact (hA.trans (hB.trans (actual_full_right_const R))).symm

/-- Algebraic exact decomposition. Adjacent physical vertices agree,
but their two actual incoming/outgoing high arms need NOT be
homotopic. The gap loop is present on the right side. -/
theorem actual_ordered_rank_caps_with_gap_loops
    {O:Set ℂ}{p:ℂ}{k:ℕ}
    (x:ℕ→ℂ)(L R C:ℕ→ℝ→ℂ)
    (hp:p∈O)
    (hL:∀j≤k,FullPath O p (x j) (L j))
    (hR:∀j<k,FullPath O p (x (j+1)) (R j))
    (hC:∀j<k,FullPath O (x j) (x (j+1)) (C j))
    (hEq:∀j<k,Lnd O (C j) (join (reversePath (L j)) (R j)))
    {z:ℂ}{H P:ℝ→ℂ}(hH:FullPath O p z H)
    (hP:FullPath O (x k) z P)
    (hLast:Lnd O P (join (reversePath (L k)) H)):
    let gaps:=fun j=>join (R j) (reversePath (L (j+1)))
    Lnd O (join (appendLiteralPath (L 0) C k) P) (join (capChain p gaps k) H):=by
  intro gaps
  have hGap(j:ℕ)(hj:j<k):FullPath O p p (gaps j):=
    (hR j hj).cat ((hL (j+1) (by omega)).reverse)
  have hLoops(j:ℕ)(hj:j≤k):FullPath O p p (capChain p gaps j):=by
    exact actual_cap_chain_full_path (fun _=>p) gaps hp (fun i hi=>hGap i (hi.trans_le hj))
  have hHead(j:ℕ)(hj:j≤k):FullPath O p (x j) (appendLiteralPath (L 0) C j):=by
    induction j with
    | zero=>exact hL 0 (Nat.zero_le _)
    | succ j ih=>exact (ih (by omega)).cat (hC j (by omega))
  have hInd:∀j≤k,Lnd O (appendLiteralPath (L 0) C j) (join (capChain p gaps j) (L j)):=by
    intro j
    induction j with
    | zero=>intro _;exact (actual_landed_left_const (hL 0 (Nat.zero_le _)).asLanded).symm
    | succ j ih=>
      intro hj
      have hjk:j<k:=by omega
      have hLC:=hL j hjk.le
      have hRC:=hR j hjk
      have hCC:=hC j hjk
      have hLoop:=hLoops j hjk.le
      have hA: Lnd O (appendLiteralPath (L 0) C (j+1))
          (join (join (capChain p gaps j) (L j)) (join (reversePath (L j)) (R j))):=
        (ih hjk.le).cat (hEq j hjk) ((hHead j hjk.le).2.2.2.trans hCC.2.2.1.symm)
      have hB:=actual_landed_concat_assoc hLoop hLC (hLC.reverse.cat hRC).asLanded
      have hCancel:=actual_reference_arm_cancel hLC hRC.asLanded
      have hD:=hLoop.refl_class.cat hCancel (by rw[hLoop.2.2.2,join_zero,hLC.2.2.1])
      have hIns:=actual_insert_reference_gap hRC (hL (j+1) hj)
      have hE:=hLoop.refl_class.cat hIns (hLoop.2.2.2.trans hRC.2.2.1.symm)
      have hF:=actual_landed_concat_assoc hLoop (hGap j hjk) (hL (j+1) hj).asLanded
      exact hA.trans (hB.trans (hD.trans (hE.trans hF.symm)))
  have hLk:=hL k le_rfl
  have hLoop:=hLoops k le_rfl
  have hA: Lnd O (join (appendLiteralPath (L 0) C k) P)
      (join (join (capChain p gaps k) (L k)) (join (reversePath (L k)) H)):=
      (hInd k le_rfl).cat hLast ((hHead k le_rfl).2.2.2.trans hP.2.2.1.symm)
  have hB:=actual_landed_concat_assoc hLoop hLk (hLk.reverse.cat hH).asLanded
  have hCancel:=actual_reference_arm_cancel hLk hH.asLanded
  have hC':=hLoop.refl_class.cat hCancel (by rw[hLoop.2.2.2,join_zero,hLk.2.2.1])
  exact hA.trans (hB.trans hC')

end GeneralMultibrot.ActualNormalizedFilledEnd
