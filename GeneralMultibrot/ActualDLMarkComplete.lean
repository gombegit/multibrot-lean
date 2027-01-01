/-
Exactly d distinct true ordinary prevertices mapping to one fixed
marked direction exhaust the full degree-d circular fiber. This
finishes the interval-selection premise from physical mark data.
-/
module
public import GeneralMultibrot.ActualDLSameSideOrdinaryDegree
@[expose] public section
noncomputable section
open Set Function
namespace GeneralMultibrot.ActualDLMarkComplete
set_option maxHeartbeats 800000

/-- There are precisely d integer-level inverse points in one true
fundamental turn, not just at most d selected labels. -/
theorem actual_complete_integer_mark_fiber {d:ℕ}(hd:0<d){g:ℝ→ℝ}
    (hg:StrictMono g)(hg0:g 0=0)(hgp:∀x,g (x+1)=g x+(d:ℝ))
    (x:Fin d→ℝ)(hxI:∀j,x j∈Ico (0:ℝ) 1)(hxi:Injective x)
    (hMarks:∀j,∃v:ℤ,g (x j)=v):
    ∀z∈Ico (0:ℝ) 1, (∃v:ℤ,g z=v)↔z∈range x:=by
  classical
  choose J hJ using hMarks
  have hg1:g 1=(d:ℝ):=by simpa only[zero_add,hg0] using hgp 0
  have hBounds(j:Fin d):0≤J j∧J j<(d:ℤ):=by
    exact ⟨by exact_mod_cast (show (0:ℝ)≤J j by rw[←hJ,←hg0];exact hg.monotone (hxI j).1),
      by exact_mod_cast (show (J j:ℝ)<(d:ℝ) by rw[←hJ,←hg1];exact hg (hxI j).2)⟩
  let f:Fin d→Fin d:=fun j=>⟨(J j).toNat,by have hb:=hBounds j;omega⟩
  have hf(j:Fin d):(f j:ℕ)=(J j).toNat:=rfl
  have hfi:Injective f:=by
    intro i j he
    have he':(J i).toNat=(J j).toNat:=congrArg Fin.val he
    have heZ:J i=J j:=by have hi:=hBounds i;have hj:=hBounds j;omega
    exact hxi (hg.injective ((hJ i).trans (heZ ▸ (hJ j).symm)))
  have hfs:Surjective f:=Finite.surjective_of_injective hfi
  intro z hz
  constructor
  · rintro ⟨v,hv⟩
    have hv0:0≤v:=by exact_mod_cast (show (0:ℝ)≤v by rw[←hv,←hg0];exact hg.monotone hz.1)
    have hvd:v<(d:ℤ):=by exact_mod_cast (show (v:ℝ)<(d:ℝ) by rw[←hv,←hg1];exact hg hz.2)
    let j:Fin d:=⟨v.toNat,by omega⟩
    obtain ⟨i,hi⟩:=hfs j
    have hNat:(J i).toNat=v.toNat:=congrArg Fin.val hi
    have heZ:J i=v:=by have hb:=hBounds i;omega
    exact ⟨i,hg.injective ((hJ i).trans (heZ ▸ hv.symm))⟩
  · rintro ⟨i,rfl⟩;exact ⟨J i,hJ i⟩

/-- Consecutive actual complete marks are consecutive integer
levels under the genuine boundary lift. This includes the wrap
gap with the fixed marked origin represented by 1. -/
theorem actual_marked_side_integer_endpoints {d:ℕ}(hd:2≤d){g:ℝ→ℝ}
    (hg:StrictMono g)(hgs:Surjective g)(hg0:g 0=0)(hgp:∀x,g (x+1)=g x+(d:ℝ))
    (x:Fin d→ℝ)(hxI:∀j,x j∈Ico (0:ℝ) 1)(hxi:Injective x)
    (hMarks:∀j,∃v:ℤ,g (x j)=v)
    {u v:ℝ}(hu:0≤u)(hv:v≤1)(huv:u<v)
    (huM:u∈range x)(hvM:v∈range x∨v=1)
    (hGap:Disjoint (Ioo u v) (range x)):
    ∃i:ℤ,g u=i∧g v=i+1:=by
  have hU:∃i:ℤ,g u=i:=by obtain ⟨j,rfl⟩:=huM;exact hMarks j
  have hV:∃i:ℤ,g v=i:=by
    rcases hvM with ⟨j,rfl⟩|rfl
    · exact hMarks j
    · refine ⟨d,?_⟩
      simpa only[zero_add,hg0,Int.cast_natCast] using hgp 0
  obtain ⟨i,hi⟩:=hU
  obtain ⟨j,hj⟩:=hV
  have hij:i<j:=by exact_mod_cast (show (i:ℝ)<j by rw[←hi,←hj];exact hg huv)
  have he:j=i+1:=by
    by_contra h
    have hh:i+1<j:=by omega
    obtain ⟨z,hz⟩:=hgs (i+1)
    have hzu:u<z:=hg.lt_iff_lt.1 (by rw[hi,hz];linarith)
    have hzv:z<v:=hg.lt_iff_lt.1 (by rw[hj,hz];exact_mod_cast hh)
    have hzI:z∈Ico (0:ℝ) 1:=⟨hu.trans hzu.le,hzv.trans_le hv⟩
    have hzM:∃a:ℤ,g z=a:=⟨i+1,by push_cast;exact hz⟩
    exact disjoint_left.1 hGap ⟨hzu,hzv⟩ ((actual_complete_integer_mark_fiber (by omega) hg hg0 hgp x hxI hxi hMarks z hzI).1 hzM)
  exact ⟨i,hi,by rw[hj,he];push_cast;rfl⟩

end GeneralMultibrot.ActualDLMarkComplete
