/-
Private general-degree Multibrot AL6.3. Exact actual consecutive
physical mark intervals: one real intervening mark is equivalent
to the side-trivial/hop relation, and a slightly padded compact
interval retaining exactly this one-mark bound can be placed
around both fine endpoint labels. This is the precise scalar
endpoint bookkeeping after genuine physical ray transfer, not
an assumed geometric classification.
-/
module
public import GeneralMultibrot.CanonicalActualHopMarkCount

@[expose] public section
open Set
open GeneralMultibrot.CanonicalActualHopMarkCount
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum

/-- Actual real lower endpoint marks in two genuine consecutive
nonempty mark-free sides: at most one intervening mark forces the
same side or directly neighboring sides, including deck shifts. -/
theorem actual_one_mark_same_or_adjacent {M:Set ℝ}{a b c d x y:ℝ}
    (ha:a∈M)(hb:b∈M)(hc:c∈M)(hd:d∈M)
    (hA:Disjoint M (Ioo a b))(hB:Disjoint M (Ioo c d))
    (hx:x∈Ioo a b)(hy:y∈Ioo c d)
    (hOne:∀u∈Ioo (min x y) (max x y),u∈M→∀v∈Ioo (min x y) (max x y),v∈M→u=v):
    (a=c∧b=d)∨b=c∨d=a:=by
  have hab:a<b:=hx.1.trans hx.2
  have hcd:c<d:=hy.1.trans hy.2
  rcases lt_trichotomy a c with h|he|h
  · have hbc:b≤c:=by
      by_contra! hp
      exact disjoint_left.mp hA hc ⟨h,hp⟩
    by_cases he:b=c
    · exact Or.inr (Or.inl he)
    have hlt:b<c:=lt_of_le_of_ne hbc he
    have hxy:x<y:=hx.2.trans (hlt.trans hy.1)
    have hI:=hOne b (by rw [min_eq_left hxy.le,max_eq_right hxy.le];exact ⟨hx.2,hlt.trans hy.1⟩)
      hb c (by rw [min_eq_left hxy.le,max_eq_right hxy.le];exact ⟨hx.2.trans hlt,hy.1⟩) hc
    exact False.elim (he hI)
  · have hbD:b=d:=by
      rcases lt_trichotomy b d with h|h|h
      · exact False.elim (disjoint_left.mp hB hb ⟨he ▸ hab,h⟩)
      · exact h
      · exact False.elim (disjoint_left.mp hA hd ⟨he.symm ▸ hcd,h⟩)
    exact Or.inl ⟨he,hbD⟩
  · have hda:d≤a:=by
      by_contra! hp
      exact disjoint_left.mp hB ha ⟨h,hp⟩
    by_cases he:d=a
    · exact Or.inr (Or.inr he)
    have hlt:d<a:=lt_of_le_of_ne hda he
    have hyx:y<x:=hy.2.trans (hlt.trans hx.1)
    have hI:=hOne d (by rw [min_eq_right hyx.le,max_eq_left hyx.le];exact ⟨hy.2,hlt.trans hx.1⟩)
      hd a (by rw [min_eq_right hyx.le,max_eq_left hyx.le];exact ⟨hy.2.trans hlt,hx.1⟩) ha
    exact False.elim (he hI)

/-- Real fine interval buffers for an actual side-trivial or hop
class. The widened CLOSED rectangle interval still crosses at
most ONE actual fine mark; this is needed to absorb the analytic
low trace error without reintroducing another ideal boundary. -/
theorem actual_hop_padded_one_mark_interval {M:Set ℝ}{a b c d x y:ℝ}
    (hx:x∈Ioo a b)(hy:y∈Ioo c d)(hA:Disjoint M (Ioo a b))(hB:Disjoint M (Ioo c d))
    (hHop:(a=c∧b=d)∨b=c∨d=a):
    ∃l u ε:ℝ,0<ε∧x∈Ioo l u∧y∈Ioo l u∧
      ∀s∈Icc (l-ε) (u+ε),s∈M→∀t∈Icc (l-ε) (u+ε),t∈M→s=t:=by
  have hAux:∃p q:ℝ,p<min x y∧max x y<q∧
      (∀s∈Ioo p q,s∈M→∀t∈Ioo p q,t∈M→s=t):=by
    rcases hHop with ⟨he₀,he₁⟩|he|he
    · have hy':y∈Ioo a b:=by rw [he₀,he₁];exact hy
      exact ⟨a,b,lt_min hx.1 hy'.1,max_lt hx.2 hy'.2,fun s hs hM=>False.elim (disjoint_left.mp hA hM hs)⟩
    · have hxy:x<y:=hx.2.trans (he ▸ hy.1)
      rw [min_eq_left hxy.le,max_eq_right hxy.le]
      refine ⟨a,d,hx.1,hy.2,?_⟩
      intro s hs hsM t ht htM
      have hEq(z:ℝ)(hz:z∈Ioo a d)(hzM:z∈M):z=b:=by
        rcases lt_trichotomy z b with h|h|h
        · exact False.elim (disjoint_left.mp hA hzM ⟨hz.1,h⟩)
        · exact h
        · exact False.elim (disjoint_left.mp hB hzM ⟨he ▸ h,hz.2⟩)
      exact (hEq s hs hsM).trans (hEq t ht htM).symm
    · have hyx:y<x:=hy.2.trans (he ▸ hx.1)
      rw [min_eq_right hyx.le,max_eq_left hyx.le]
      refine ⟨c,b,hy.1,hx.2,?_⟩
      intro s hs hsM t ht htM
      have hEq(z:ℝ)(hz:z∈Ioo c b)(hzM:z∈M):z=d:=by
        rcases lt_trichotomy z d with h|h|h
        · exact False.elim (disjoint_left.mp hB hzM ⟨hz.1,h⟩)
        · exact h
        · exact False.elim (disjoint_left.mp hA hzM ⟨he ▸ h,hz.2⟩)
      exact (hEq s hs hsM).trans (hEq t ht htM).symm
  obtain ⟨p,q,hp,hq,hMark⟩:=hAux
  let l:=(p+min x y)/2
  let u:=(q+max x y)/2
  let ε:=min (l-p) (q-u)/2
  have hpl:p<l:=by dsimp [l];linarith
  have hl:l<min x y:=by dsimp [l];linarith
  have hqu:u<q:=by dsimp [u];linarith
  have hu:max x y<u:=by dsimp [u];linarith
  have hε:0<ε:=half_pos (lt_min (sub_pos.mpr hpl) (sub_pos.mpr hqu))
  have hεp:ε<l-p:=(half_lt_self (lt_min (sub_pos.mpr hpl) (sub_pos.mpr hqu))).trans_le (min_le_left _ _)
  have hεq:ε<q-u:=(half_lt_self (lt_min (sub_pos.mpr hpl) (sub_pos.mpr hqu))).trans_le (min_le_right _ _)
  have hS:Icc (l-ε) (u+ε)⊆Ioo p q:=fun z hz=>⟨by linarith [hz.1,hεp],by linarith [hz.2,hεq]⟩
  exact ⟨l,u,ε,hε,⟨hl.trans_le (min_le_left _ _),(le_max_left _ _).trans_lt hu⟩,
    ⟨hl.trans_le (min_le_right _ _),(le_max_right _ _).trans_lt hu⟩,fun s hs hsm t ht htm=>hMark s (hS hs) hsm t (hS ht) htm⟩

end GeneralMultibrot.CanonicalFullContinuum
