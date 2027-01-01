/- Exact real-angle representations for holes of a compact family
in a short containing arc: an inner hole has both endpoints in the
arc, while the only exterior hole connects the right endpoint to
the next turn of the left endpoint. -/
module
public import GeneralMultibrot.ActualPrimitiveUnlinkedGapContainment
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.ActualPrimitiveAngularGapSpan
set_option maxHeartbeats 2000000

structure AngleGap (S:Set ℂ)(a b:ℝ):Prop where
  lt:a<b
  le:b≤a+1
  left:phaseAngle a∈S
  right:phaseAngle b∈S
  empty:∀t∈Ioo a b,phaseAngle t∉S

lemma AngleGap.translate {S:Set ℂ}{a b:ℝ}(G:AngleGap S a b)(k:ℤ):
    AngleGap S (a+k) (b+k):=by
  refine ⟨by linarith[G.lt],by linarith[G.le],by rw[phaseAngle_add_int];exact G.left,
    by rw[phaseAngle_add_int];exact G.right,?_⟩
  intro t ht h
  let s:=t-(k:ℝ)
  have hS:s∈Ioo a b:=by dsimp[s];constructor<;>linarith[ht.1,ht.2]
  have he:phaseAngle s=phaseAngle t:=by
    dsimp[s]
    rw[show t-(k:ℝ)=t+((-k:ℤ):ℝ) by simp [sub_eq_add_neg],phaseAngle_add_int]
  exact G.empty s hS (he.symm ▸ h)

theorem actual_oriented_gap_representatives {S:Set ℂ}
    {l r:ℝ}(hlr:l≤r)(hWidth:r<l+1)
    (hS:S⊆phaseAngle ''Icc l r)(hl:phaseAngle l∈S)(hr:phaseAngle r∈S)
    {a b:ℝ}(G:AngleGap S a b):
    ∃k:ℤ,
      (a+(k:ℝ)∈Icc l r∧b+(k:ℝ)∈Icc l r)∨
      (a+(k:ℝ)=r∧b+(k:ℝ)=l+1):=by
  obtain ⟨x,hx,he⟩:=hS G.left
  obtain ⟨k,hk⟩:=phaseAngle_eq_iff.1 he
  let A:=a+(k:ℝ)
  let B:=b+(k:ℝ)
  have hA:A=x:=hk.symm
  have hAr:A∈Icc l r:=hA.symm ▸ hx
  have G':AngleGap S A B:=G.translate k
  obtain ⟨y,hy,hye⟩:=hS G'.right
  obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 hye
  have hjL:(-2:ℝ)<(j:ℝ):=by linarith[G'.le,G'.lt,hAr.2,hy.1,hWidth]
  have hjU:(j:ℝ)<1:=by linarith[G'.lt,hAr.1,hy.2,hWidth]
  have hjL':(-2:ℤ)<j:=by exact_mod_cast hjL
  have hjU':j<1:=by exact_mod_cast hjU
  have hjCases:j=0∨j= -1:=by omega
  refine ⟨k,?_⟩
  rcases hjCases with h|h
  · left
    have e:B=y:=by simpa[h] using hj.symm
    exact ⟨hAr,show B ∈ Icc l r from e.symm ▸ hy⟩
  · right
    have hB:B=y+1:=by rw[h] at hj;push_cast at hj;linarith
    have hArEq:A=r:=by
      by_contra hne
      have hlt:A<r:=lt_of_le_of_ne hAr.2 hne
      exact G'.empty r ⟨hlt,by linarith[hy.1,hB,hWidth]⟩ hr
    have hyEq:y=l:=by
      by_contra hne
      have hlt:l<y:=lt_of_le_of_ne hy.1 (Ne.symm hne)
      have hL:phaseAngle (l+1)∈S:=by
        rw[show l+1=l+((1:ℤ):ℝ) by norm_num,phaseAngle_add_int];exact hl
      exact G'.empty (l+1) ⟨by linarith[hArEq,hWidth],by linarith[hB,hlt]⟩ hL
    exact ⟨hArEq,hB.trans (by rw [hyEq])⟩

lemma actual_gap_length_inner_or_exterior {S:Set ℂ}
    {l r:ℝ}(hlr:l≤r)(hWidth:r<l+1)
    (hS:S⊆phaseAngle ''Icc l r)(hl:phaseAngle l∈S)(hr:phaseAngle r∈S)
    {a b:ℝ}(G:AngleGap S a b):
    b-a≤r-l∨b-a=1-(r-l):=by
  obtain ⟨k,h|h⟩:=actual_oriented_gap_representatives hlr hWidth hS hl hr G
  · exact Or.inl (by linarith[h.1.1,h.2.2])
  · exact Or.inr (by linarith[h.1,h.2])

lemma actual_gap_length_bound_from_short_span {S:Set ℂ}
    {l r:ℝ}(hlr:l≤r)(hWidth:r-l≤1/2)
    (hS:S⊆phaseAngle ''Icc l r)(hl:phaseAngle l∈S)(hr:phaseAngle r∈S)
    {a b:ℝ}(G:AngleGap S a b):b-a≤1-(r-l):=by
  rcases actual_gap_length_inner_or_exterior hlr (by linarith) hS hl hr G with h|h <;> linarith

end GeneralMultibrot.ActualPrimitiveAngularGapSpan
