/-
Exact local chart two-return slots for the chosen target ordinary
side list, with the actual common-cap coordinate and the same
physical fixed-mark fibre.  The analytic low germ is carried
through both turns and the true common-cap map.
-/
module
public import GeneralMultibrot.ActualDLMarkedAnchorSide
public import GeneralMultibrot.ActualDLTwoPetalSlots

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1600000

/-- Every true complete target marked side has two exact local
return slots in its corresponding source side.  The source/target
side labels are determined by the literal common-cap map. -/
theorem actual_adjacent_target_side_slot_images
    {U K V Q:Set ℂ}(A:RingCoordinates U K)(D:RingCoordinates V Q)
    (RD:ReflectedOrdinaryEnd D.theta D.P D.h)
    {ι:ℂ→ℂ}(E:EndTransport A.P D.P ι A.h D.h)
    {d:ℕ}(hd:2≤d){μ:ℝ→ℝ}(μm:StrictMono μ)(μs:Surjective μ)
    (μp:∀x,μ (x+1)=μ x+(d:ℝ)){a₀:ℝ}{l:ℤ}(ha:μ a₀=a₀+l)
    {n:ℕ}{s:ℕ→ℝ}(hs:∀i<n,s i<s (i+1))(hsp:s n=s 0+1)
    {Ct:Set ℂ}(hCt:∀x:ℝ,RD.axisPhase x∈Ct↔∃i:Fin n,∃l:ℤ,x=s i+l)
    (hFiber:∀x:ℝ,RD.axisPhase (E.k x)∈Ct↔∃j:ℤ,μ x=a₀+j)
    (i:Fin n):
    ∃a c a₁ c₁ a₂ c₂:ℝ,∃j k:ℤ,
      E.k a=s i∧E.k c=s (i+1)∧
      a≤a₁∧a₁<c₁∧c₁≤a₂∧a₂<c₂∧c₂≤c∧
      (E.k∘(μ^[2])) '' Ioo a₁ c₁=Ioo (s i+j) (s (i+1)+j)∧
      (E.k∘(μ^[2])) '' Ioo a₂ c₂=Ioo (s i+k) (s (i+1)+k):=by
  obtain ⟨a,ha'⟩:=E.ks (s i)
  obtain ⟨c,hc'⟩:=E.ks (s (i+1))
  have hac:a<c:=E.km.lt_iff_lt.1 (by rw [ha',hc'];exact hs i i.isLt)
  have hMarkA:RD.axisPhase (E.k a)∈Ct:=(hCt _).mpr ⟨i,0,by simpa using ha'⟩
  have hMarkC:RD.axisPhase (E.k c)∈Ct:=by
    apply (hCt _).mpr
    by_cases hi:i.val+1<n
    · exact ⟨⟨i.val+1,hi⟩,0,by simpa using hc'⟩
    · have he:i.val+1=n:=by omega
      refine ⟨⟨0,i.pos⟩,1,?_⟩
      simpa [he,hsp] using hc'
  have hGap:∀x∈Ioo a c,¬∃j:ℤ,μ x=a₀+j:=by
    intro x hx hm
    have hmark:RD.axisPhase (E.k x)∈Ct:=(hFiber _).mpr hm
    have hI:E.k x∈Ioo (s i) (s (i+1)):=⟨by rw [←ha'];exact E.km hx.1,by rw [←hc'];exact E.km hx.2⟩
    exact actual_sorted_interval_mark_free RD s hs hsp hCt (i:=i) (n:=0) (x:=E.k x) (by simpa using hI) hmark
  obtain ⟨a₁,c₁,a₂,c₂,j,k,h₁,h₂,h₃,h₄,h₅,_,hImg₁,hImg₂⟩:=
    actual_adjacent_mark_two_return_slots hd μm μs μp ha hac ((hFiber _).mp hMarkA) ((hFiber _).mp hMarkC) hGap
  have hDeck:∀x:ℝ,∀n:ℤ,E.k (x+n)=E.k x+n:=by
    intro x n
    simpa using actual_real_return_integer_period (D:=1) (by simpa using E.kp) x n
  have hImg(a' c':ℝ)(j:ℤ)(h:(μ^[2]) '' Ioo a' c'=Ioo (a+j) (c+j)):
      (E.k∘(μ^[2])) '' Ioo a' c'=Ioo (s i+j) (s (i+1)+j):=by
    rw [image_comp,h,actual_real_increasing_full_interval E.km E.ks,hDeck,hDeck,ha',hc']
  exact ⟨a,c,a₁,c₁,a₂,c₂,j,k,ha',hc',h₁,h₂,h₃,h₄,h₅,hImg _ _ _ hImg₁,hImg _ _ _ hImg₂⟩

/-- The real two-return slot image has the actual physical analytic
germ in the chosen target petal, including the common-cap map. -/
theorem actual_two_return_low_common_cap {U K V Q:Set ℂ}
    (A:RingCoordinates U K)(D:RingCoordinates V Q)
    {ι:ℂ→ℂ}(E:EndTransport A.P D.P ι A.h D.h)
    {μ:ℝ→ℝ}{L F:ℂ→ℂ}
    (hL:∀x:ℝ,Tendsto L (𝓝[S A.h] (x:ℂ)) (𝓝[S A.h] (μ x:ℂ)))
    (hComm:∀x:ℝ,∀ᶠ z in 𝓝[S A.h] (x:ℂ),A.P (L z)=F (A.P z)):
    (∀x:ℝ,Tendsto (E.T∘(L^[2])) (𝓝[S A.h] (x:ℂ)) (𝓝[S D.h] (((E.k∘(μ^[2])) x:ℝ):ℂ)))∧
    (∀x:ℝ,∀ᶠ z in 𝓝[S A.h] (x:ℂ),D.P ((E.T∘(L^[2])) z)=(ι∘(F^[2])) (A.P z)):=by
  have hEL:∀x:ℝ,Tendsto E.T (𝓝[S A.h] (x:ℂ)) (𝓝[S D.h] (E.k x:ℂ)):=fun x=>
    tendsto_nhdsWithin_iff.mpr ⟨E.low x,eventually_mem_nhdsWithin.mono E.m⟩
  refine ⟨?_,?_⟩
  · intro x
    exact (hEL ((μ^[2]) x)).comp (actual_low_germ_iterate hL hComm 2 x).1
  · intro x
    obtain ⟨h₂,hC₂⟩:=actual_low_germ_iterate hL hComm 2 x
    have hMem:∀ᶠ z in 𝓝[S A.h] (x:ℂ),(L^[2]) z∈S A.h:=
      h₂.eventually eventually_mem_nhdsWithin
    filter_upwards [hMem,hC₂] with z hz h
    change D.P (E.T ((L^[2]) z))=ι ((F^[2]) (A.P z))
    rw [E.c _ hz,h]

end GeneralMultibrot.ActualDLRealAttachment
