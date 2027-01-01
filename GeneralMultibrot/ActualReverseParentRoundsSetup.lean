/- Reverse the actual marked cycle, preserving its literal parent
strips and its degree census. The calibrated internal-channel deck
is inserted on the FIRST step only; the same inverse is used at all
later steps. No round-dependent change of the chosen marks. -/
module
public import GeneralMultibrot.ActualReverseMarkedCycleIndex
public import GeneralMultibrot.ActualBasedChannelTransition
public import GeneralMultibrot.ActualEmbeddedRoundsStep
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4000000

theorem actual_reverse_parent_rounds_setup {d q:ℕ}(hd:2≤d)(hq:2≤q)
    {Y:Set ℂ}{p:ℂ→ℂ}{P:Fin q→ℂ→ℂ}{h:Fin q→ℝ}
    (L:∀i,ActualLiftedEnd p (P i) (h i))
    {N:Filter ℂ}(E:AF Y N (P ⟨0,by omega⟩) (h ⟨0,by omega⟩))
    {m H C:ℝ}(hm:0<m)(hC:0≤C)(hSize:∀i,m≤h i∧h i≤H)
    (x:Fin q→ℂ)(hx:∀i,x i∈S (h i)∧(x i).im=h i/2∧dd 0 ((L i).T' (x i))≤C)
    {I R F:ℂ→ℂ}(hId:DifferentiableOn ℂ I (ball 0 1))(hIm:MapsTo I (ball 0 1) (ball 0 1))(hI0:I 0=0)
    (hBack:∀z∈ball (0:ℂ) 1,F (R (I z))=R z)
    (hRp:∀u∈ball (0:ℂ) 1,∀v∈ball (0:ℂ) 1,p u=p v→R u=R v)
    (e:Fin q→ℕ)(he:∀i,0<e i∧e i≤d)(hCrit:∃i,2≤e i)
    (Φ:Fin q→ℂ→ℂ)
    (hΦ:∀i,DifferentiableOn ℂ (Φ i) (S (h (childSuccessor hq i)))∧
      MapsTo (Φ i) (S (h (childSuccessor hq i))) (S (h i))∧
      (∀z∈S (h (childSuccessor hq i)),Φ i (z+(e i:ℂ))=Φ i z+1)∧
      ∀z∈S (h (childSuccessor hq i)),(L i).T' (Φ i z)=I ((L (childSuccessor hq i)).T' z))
    (j:ℤ)(hj:|(j:ℝ)|≤d):
    let idx:=reverseChildIndex hq
    let A:=fun i:ℕ=>(L (idx i)).T'
    let hh:=fun i:ℕ=>h (idx i)
    let xx:=fun i:ℕ=>x (idx i)
    let ee:=fun i:ℕ=>e (idx (i+1))
    (∀i≤q,m≤hh i∧hh i≤H)∧hh q=hh 0∧
    (∀i≤q,Nonempty (EmbeddedMarkedStrip (hh i) H (A i)))∧
    (∀i≤q,xx i∈S (hh i)∧(xx i).im=hh i/2∧dd 0 (A i (xx i))≤C)∧
    (∀i<q,0<ee i∧ee i≤d)∧(∃i<q,2≤ee i)∧
    (∀z,A q z=A 0 z)∧
    ∃D:ℂ→ℂ,DifferentiableOn ℂ D (ball 0 1)∧MapsTo D (ball 0 1) (ball 0 1)∧
      (∀z∈ball (0:ℂ) 1,p (D z)=p z)∧
      (∀z∈S (hh 0),D (A 0 z)=A 0 (z+j))∧
    let II:=fun i:ℕ=>if i=0 then I∘D else I
    let Ψ:=fun i:ℕ=>fun z:ℂ=>Φ (idx (i+1)) (if i=0 then z+j else z)
    (∀i<q,DifferentiableOn ℂ (II i) (ball 0 1)∧MapsTo (II i) (ball 0 1) (ball 0 1)∧
      dd 0 (II i 0)≤2*C+π*(d:ℝ)/m)∧
    (∀i<q,DifferentiableOn ℂ (Ψ i) (S (hh i))∧MapsTo (Ψ i) (S (hh i)) (S (hh (i+1)))∧
      ∀z∈S (hh i),Ψ i (z+(ee i:ℂ))=Ψ i z+1)∧
    (∀i<q,∀z∈S (hh i),A (i+1) (Ψ i z)=II i (A i z))∧
    (∀i<q,∀z∈ball (0:ℂ) 1,F (R (II i z))=R z):=by
  intro idx A hh xx ee
  have hi0:idx 0=⟨0,by omega⟩:=reverseChildIndex_zero hq
  have hLast:idx q=idx 0:=reverseChildIndex_last hq
  have hs(i:ℕ)(hi:i<q):childSuccessor hq (idx (i+1))=idx i:=reverseChildIndex_step hq hi
  have hCrit':∃i<q,2≤ee i:=by
    obtain ⟨a,ha⟩:=hCrit
    obtain ⟨i,hi,hie⟩:=reverseChildIndex_all hq a
    exact ⟨i,hi,by change 2≤e (reverseChildIndex hq (i+1));rw[hie];exact ha⟩
  have hEA(i:ℕ):Nonempty (EmbeddedMarkedStrip (hh i) H (A i)):=by
    refine ⟨⟨hh i,hm.trans_le (hSize _).1,(hSize _).2,p,P (idx i),L (idx i),
      id,differentiableOn_id,mapsTo_id _,?_,?_⟩⟩ <;> simp[A]
  obtain ⟨D,hDd,hDm,hDp,hDA,hD0⟩:=actual_based_end_deck_shift E (L ⟨0,by omega⟩)
    hm (hSize _).1 (hx _).1 (hx _).2.1 (hx _).2.2 j
  have hDA':∀z∈S (hh 0),D (A 0 z)=A 0 (z+j):=by
    intro z hz
    change z∈S (h (idx 0)) at hz
    change D ((L (idx 0)).T' z)=(L (idx 0)).T' (z+j)
    rw[hi0] at hz ⊢
    exact hDA _ hz
  have hDmove:dd 0 (D 0)≤2*C+π*(d:ℝ)/m:=hD0.trans (add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj Real.pi_pos.le) hm.le) _)
  refine ⟨fun i _=>hSize _,by dsimp[hh];rw[hLast],fun i _=>hEA i,fun i _=>hx _,
    fun i _=>he _,hCrit',fun z=>by dsimp[A];rw[hLast],D,hDd,hDm,hDp,hDA',?_⟩
  intro II Ψ
  have hII:∀i<q,DifferentiableOn ℂ (II i) (ball 0 1)∧MapsTo (II i) (ball 0 1) (ball 0 1)∧
      dd 0 (II i 0)≤2*C+π*(d:ℝ)/m:=by
    intro i hi
    by_cases h0:i=0
    · simp only[II,h0,if_pos rfl]
      have H₀:(0:ℂ)∈ball 0 1:=by simp
      have H:=dd_map hId hIm (mem_ball_zero_iff.1 H₀) (mem_ball_zero_iff.1 (hDm H₀))
      rw[hI0] at H
      exact ⟨hId.comp hDd hDm,hIm.comp hDm,H.trans hDmove⟩
    · simp only[II,h0,if_false,hI0,dd_self]
      exact ⟨hId,hIm,by positivity⟩
  have hΨ:∀i<q,DifferentiableOn ℂ (Ψ i) (S (hh i))∧MapsTo (Ψ i) (S (hh i)) (S (hh (i+1)))∧
      ∀z∈S (hh i),Ψ i (z+(ee i:ℂ))=Ψ i z+1:=by
    intro i hi
    have H:=hΦ (idx (i+1))
    rw[hs i hi] at H
    by_cases h0:i=0
    · have hSh:MapsTo (fun z:ℂ=>z+j) (S (hh i)) (S (hh i)):=fun z hz=>add_mem hz j
      have heq:Ψ i=(fun z=>Φ (idx (i+1)) (z+j)):=by funext z;simp[Ψ,h0]
      rw[heq]
      refine ⟨H.1.comp (by fun_prop) hSh,H.2.1.comp hSh,?_⟩
      intro z hz
      change Φ (idx (i+1)) (z+(ee i:ℂ)+j)=Φ (idx (i+1)) (z+j)+1
      rw[show z+(ee i:ℂ)+j=z+j+ee i by ring]
      exact H.2.2.1 _ (hSh hz)
    · simpa only[Ψ,h0,if_false,hh,ee] using ⟨H.1,H.2.1,H.2.2.1⟩
  refine ⟨hII,hΨ,?_,?_⟩
  · intro i hi z hz
    have H:=hΦ (idx (i+1))
    rw[hs i hi] at H
    by_cases h0:i=0
    · subst i
      simp only[Ψ,II,if_pos rfl,Function.comp_apply]
      rw[hDA' _ hz]
      exact H.2.2.2 _ (add_mem hz j)
    · simp only[Ψ,II,h0,if_false]
      exact H.2.2.2 _ hz
  · intro i hi z hz
    by_cases h0:i=0
    · simp only[II,h0,if_pos rfl,Function.comp_apply]
      rw[hBack _ (hDm hz),hRp _ (hDm hz) _ hz (hDp _ hz)]
    · simpa only[II,h0,if_false] using hBack _ hz

end GeneralMultibrot.ActualNormalizedFilledEnd
