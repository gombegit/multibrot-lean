/- An actual peripheral deck normalizer via the existing general
physical canonical strip system. A nontrivial lift has a bounded
nonempty real ideal interval Jv. A nonzero period of Jv is
impossible. This replaces a separate free-group malnormality axiom.
The input relation is deduced from a true lifted homotopy square
in the subsequent endpoint-track layer. -/
module
public import GeneralMultibrot.CanonicalIdealB
@[expose] public section
noncomputable section
open Set Topology Filter Function Complex
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
namespace GeneralMultibrot.ActualPrimitivePeripheralNormalizer
set_option maxHeartbeats 2100000
variable {ι:Type*}{Y:Set ℂ}{F:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y F P h)

theorem actual_no_nonzero_period_Ioo {lo hi m:ℝ}(hI:lo<hi)(hm:m≠0)
    (hPer:∀x∈Ioo lo hi,x+m∈Ioo lo hi):False:=by
  rcases hm.lt_or_gt with hneg|hpos
  · let δ:=min ((hi-lo)/2) ((-m)/2)
    have hp:0<δ:=lt_min (by linarith) (by linarith)
    have hδ:δ≤(hi-lo)/2:=min_le_left _ _
    have hmδ:δ≤(-m)/2:=min_le_right _ _
    have he:lo+δ∈Ioo lo hi:=⟨by linarith,by linarith⟩
    have hh:lo<lo+δ+m:=(hPer _ he).1
    linarith
  · let δ:=min ((hi-lo)/2) (m/2)
    have hp:0<δ:=lt_min (by linarith) (by linarith)
    have hδ:δ≤(hi-lo)/2:=min_le_left _ _
    have hmδ:δ≤m/2:=min_le_right _ _
    have he:hi-δ∈Ioo lo hi:=⟨by linarith,by linarith⟩
    have hh:hi-δ+m<hi:=(hPer _ he).2
    linarith

include H

/-- Actual marked peripheral deck normalization, including distinct
candidate physical ends. The exact nonzero source translation
period alone forces the same physical end label and integer shift. -/
theorem actual_peripheral_normalizer {e f:ι}{T T':ℂ→ℂ}
    (L:Lift (P e) (P f) (h e) (h f) T T')
    {m n:ℤ}(hm:m≠0)
    (hRel:∀z∈S (h e),T (z+m)=T z+n):
    e=f∧∃k:ℤ,∀z∈S (h e),T z=z+k:=by
  rcases H.dich L with hN|hTr
  · exfalso
    obtain ⟨lo,hi,hI,hJ⟩:=H.Jv_Ioo L hN
    have hPer:∀x∈Ioo lo hi,x+(m:ℝ)∈Ioo lo hi:=by
      intro x hx
      have hx':x∈Jv (h e) (h f) T:=hJ.symm ▸ hx
      obtain ⟨z,hz,hLow,hxZ⟩:=hx'
      have hNew:x+(m:ℝ)∈Jv (h e) (h f) T:=by
        refine ⟨z+m,add_mem hz m,?_,?_⟩
        · rw [hRel z hz];exact add_mem hLow n
        · simp [hxZ]
      exact hJ ▸ hNew
    exact actual_no_nonzero_period_Ioo hI (by exact_mod_cast hm) hPer
  · exact hTr

/-- The real lifted loop comparison needs only one actual point of
the same deck intertwining. Uniqueness of physical analytic lifts
propagates the relation on the full universal strip. -/
theorem actual_peripheral_normalizer_at {e f:ι}{T T':ℂ→ℂ}
    (L:Lift (P e) (P f) (h e) (h f) T T')
    {m n:ℤ}(hm:m≠0){w:ℂ}(hw:w∈S (h e))(hEq:T (w+m)=T w+n):
    e=f∧∃k:ℤ,∀z∈S (h e),T z=z+k:=by
  have hF:ContinuousOn (fun z:ℂ=>T (z+m)) (S (h e)):=
    L.d.continuousOn.comp (by fun_prop) (fun z hz=>add_mem hz m)
  have hG:ContinuousOn (fun z:ℂ=>T z+n) (S (h e)):=
    L.d.continuousOn.add continuousOn_const
  have hMap:MapsTo (fun z:ℂ=>T (z+m)) (S (h e)) (S (h f)):=
    fun z hz=>L.m (add_mem hz m)
  have hDeck(z:ℂ)(hz:z∈S (h e)):P f (T (z+m))=P f (T z+n):=by
    rw [L.c _ (add_mem hz m),(H.af e).per hz m,(H.af f).per (L.m hz) n,L.c z hz]
  have hRel:∀z∈S (h e),T (z+m)=T z+n:=
    (H.af f).uniq (convex_S (h e)).isPreconnected hF hG hMap hDeck hw hEq
  exact actual_peripheral_normalizer H L hm hRel
end GeneralMultibrot.ActualPrimitivePeripheralNormalizer
#print axioms GeneralMultibrot.ActualPrimitivePeripheralNormalizer.actual_peripheral_normalizer
#print axioms GeneralMultibrot.ActualPrimitivePeripheralNormalizer.actual_peripheral_normalizer_at
