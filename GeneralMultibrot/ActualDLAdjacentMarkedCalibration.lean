/-
Exact adjacent source-side return. Choose the complete finite
ordinary source mark list as the entire preimage of the genuine
target mark list under the true monotone covering boundary lift.
Then every consecutive source side maps onto exactly one
consecutive target side. No equal Euclidean angular widths.
-/
module
public import GeneralMultibrot.ActualDLInverseFiniteSideMarks

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDLInverseFiniteSideMarks
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1100000

lemma actual_next_sorted_mark {θ P:ℂ→ℂ}{h:ℝ}
    (R:ReflectedOrdinaryEnd θ P h){C:Set ℂ}{m:ℕ}
    (r:ℕ→ℝ)(hper:r m=r 0+1)
    (hCover:∀x:ℝ,R.axisPhase x∈C↔∃i:Fin m,∃n:ℤ,x=r i+n)
    (i:Fin m)(n:ℤ):R.axisPhase (r (i+1)+n)∈C:=by
  apply (hCover _).2
  by_cases hi:i.val+1<m
  · exact ⟨⟨i.val+1,hi⟩,n,rfl⟩
  · have he:i.val+1=m:=by omega
    refine ⟨⟨0,by omega⟩,n+1,?_⟩
    change r (i.val+1)+(n:ℝ)=r 0+((n+1:ℤ):ℝ)
    rw [he,hper]
    push_cast
    ring

/-- Every physical complete adjacent source ordinary side maps to
one whole adjacent target ordinary side, using exact marked preimage
equivalence in the same actual real coordinates. -/
theorem actual_consecutive_marked_side_return
    {θ P θ' P':ℂ→ℂ}{h k:ℝ}
    (R:ReflectedOrdinaryEnd θ P h)(S:ReflectedOrdinaryEnd θ' P' k)
    {C C':Set ℂ}{m n:ℕ}(r s:ℕ→ℝ)
    (hr:∀i<m,r i<r (i+1))(hrp:r m=r 0+1)
    (hs:∀i<n,s i<s (i+1))(hsp:s n=s 0+1)
    (hR:∀x:ℝ,R.axisPhase x∈C↔∃i:Fin m,∃l:ℤ,x=r i+l)
    (hS:∀x:ℝ,S.axisPhase x∈C'↔∃i:Fin n,∃l:ℤ,x=s i+l)
    {g:ℝ→ℝ}(gc:Continuous g)(gm:StrictMono g)
    (hMark:∀x:ℝ,R.axisPhase x∈C↔S.axisPhase (g x)∈C')
    (i:Fin m)(j:ℤ):
    ∃l:Fin n,∃p:ℤ,g (r i+j)=s l+p∧g (r (i+1)+j)=s (l+1)+p∧
      g '' Ioo (r i+j) (r (i+1)+j)=Ioo (s l+p) (s (l+1)+p):=by
  let a:=r i+(j:ℝ)
  let b:=r (i+1)+(j:ℝ)
  have hab:a<b:=by dsimp [a,b];linarith [hr i i.isLt]
  have haMark:R.axisPhase a∈C:=(hR a).2 ⟨i,j,rfl⟩
  have hbMark:R.axisPhase b∈C:=actual_next_sorted_mark R r hrp hR i j
  obtain ⟨l,p,ha,hlt,hLe,hFree⟩:=actual_full_side_between_marks S s hs hsp hS
    ((hMark a).1 haMark) ((hMark b).1 hbMark) (gm hab)
  have hB:s (l+1)+(p:ℝ)=g b:=by
    by_contra hne
    have hlt':s (l+1)+(p:ℝ)<g b:=lt_of_le_of_ne hLe hne
    have hLo:g a<s (l+1)+(p:ℝ):=ha.symm ▸ hlt
    have hImg:g '' Ioo a b=Ioo (g a) (g b):=gc.image_Ioo_of_strictMono gm
    obtain ⟨z,hz,hzEq⟩:=show s (l+1)+(p:ℝ)∈g '' Ioo a b from hImg.symm ▸ ⟨hLo,hlt'⟩
    have hm':S.axisPhase (g z)∈C':=hzEq.symm ▸ actual_next_sorted_mark S s hsp hS l p
    exact actual_sorted_interval_mark_free R r hr hrp hR hz ((hMark z).2 hm')
  refine ⟨l,p,ha,hB.symm,?_⟩
  change g '' Ioo a b=Ioo (s l+p) (s (l+1)+p)
  rw [gc.image_Ioo_of_strictMono gm,ha,←hB]

end GeneralMultibrot.ActualDLRealAttachment
