/- Actual local/cross-surface H4 inclusion square. One common
physical old collar fixes the exact shift of the globally chosen
fine end transport, and derives the actual global degree-one deck.
The physical projection may have many other sheets; only the
true one-hole collar fibers and real degree-one local inclusions
are used. -/
module
public import GeneralMultibrot.ActualDLH4CommonInclusion
public import GeneralMultibrot.ActualDLH4InitialMark

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2100000

/-- Actual arbitrary target AF end transport, shifted by its true
integer deck. Unlike a whole one-hole-ring transport, the target
cover may have arbitrary other physical holes. -/
def shiftedH4EndTransport {Y:Set ℂ}{N:Filter ℂ}{P Q f:ℂ→ℂ}{h k:ℝ}
    (A:AF Y N Q k)(E:EndTransport P Q f h k)(n:ℤ):EndTransport P Q f h k where
  T:=fun z=>E.T z+n
  k:=fun x=>E.k x+n
  d:=E.d.add_const _
  m:=fun z hz=>CanonicalIdeal.add_mem (E.m hz) n
  c:=fun z hz=>by rw [A.per (E.m hz) n,E.c _ hz]
  per:=fun z hz=>by rw [E.per _ hz];ring
  kc:=E.kc.add continuous_const
  km:=fun x y h=>by change E.k x+(n:ℝ)<E.k y+(n:ℝ);linarith [E.km h]
  ks:=fun y=>by
    obtain ⟨x,hx⟩:=E.ks (y-n)
    refine ⟨x,?_⟩;change E.k x+(n:ℝ)=y;rw [hx];ring
  kp:=fun x=>by rw [E.kp];ring
  low:=fun x=>by simpa using (E.low x).add_const (n:ℂ)

/-- One actual degree-one strip deck law extends to every integer. -/
theorem actual_H4_complex_deck_one {h:ℝ}{L:ℂ→ℂ}
    (Lp:∀z∈S h,L (z+1)=L z+1):
    ∀z∈S h,∀n:ℤ,L (z+(n:ℂ))=L z+n:=by
  intro z hz n
  induction n using Int.induction_on with
  | zero=>simp
  | succ n ih=>
    have he:=Lp (z+(n:ℂ)) (add_mem hz n)
    push_cast at ih ⊢
    rw [show z+((n:ℂ)+1)=(z+(n:ℂ))+1 by ring,he,ih]
    ring
  | pred n ih=>
    have he:=Lp (z+((-(n:ℤ)-1:ℤ):ℂ)) (add_mem hz (-(n:ℤ)-1))
    push_cast at ih he ⊢
    rw [show z+(-(n:ℂ)-1)+1=z+(-(n:ℂ)) by ring,ih] at he
    linear_combination -he

/-- Actual common coarse/fine inclusion square on the whole local
new ring. The chosen global inclusion has exact deck one, and
shifting the new global low transport by ONE true integer aligns
it with the already pinned old cap transport. -/
theorem actual_H4_align_local_nested_transport {U K T Y Y' W:Set ℂ}{N N' N₀:Filter ℂ}
    (A:RingCoordinates U K)(B:RingCoordinates U T)
    {P Q f:ℂ→ℂ}{h k:ℝ}(HF:AF Y N P h)(HC:AF Y' N' Q k)
    (E₀:EndTransport A.P Q f A.h k)(E₁:EndTransport B.P P f B.h h)
    {J L:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Je:∀z∈S B.h,A.P (J z)=B.P z)(Jp:∀z∈S B.h,J (z+1)=J z+1)
    (Ld:DifferentiableOn ℂ L (S h))(Lm:MapsTo L (S h) (S k))(Le:∀z∈S h,Q (L z)=P z)
    {P₀ L₀:ℂ→ℂ}{h₀:ℝ}(C₀:AF W N₀ P₀ h₀)
    (L₀m:MapsTo L₀ (S h₀) (S k))(L₀e:∀z∈S h₀,Q (L₀ z)=P₀ z)
    (L₀p:∀z∈S h₀,∀n:ℤ,L₀ (z+(n:ℂ))=L₀ z+n)
    (hFib₀:∀z∈S h₀,∀w∈S h₀,P₀ z=P₀ w→∃n:ℤ,w=z+n)
    {z₀:ℂ}(hz₀:z₀∈S B.h)(hAnchor₀:E₀.T (J z₀)∈L₀ '' S h₀)(hAnchor₁:L (E₁.T z₀)∈L₀ '' S h₀):
    (∀z∈S h,∀n:ℤ,L (z+(n:ℂ))=L z+n)∧
    ∃n:ℤ,∀z∈S B.h,L ((shiftedH4EndTransport HF E₁ n).T z)=E₀.T (J z):=by
  have hPhys:∀z∈S B.h,Q (E₀.T (J z))=Q (L (E₁.T z)):=by
    intro z hz;rw [E₀.c _ (Jm hz),Je _ hz,Le _ (E₁.m hz),E₁.c _ hz]
  obtain ⟨n,hn⟩:=actual_H4_same_lower_collar_deck HC C₀ L₀m L₀e L₀p hFib₀ hAnchor₀ hAnchor₁ (hPhys _ hz₀)
  have hEq:∀z∈S B.h,L (E₁.T z)=E₀.T (J z)+n:=HC.uniq (convex_S _).isPreconnected
    (Ld.continuousOn.comp E₁.d.continuousOn E₁.m)
    ((E₀.d.continuousOn.comp Jd.continuousOn Jm).add continuousOn_const) (Lm.comp E₁.m)
    (fun z hz=>by rw [HC.per (E₀.m (Jm hz)) n];exact (hPhys _ hz).symm) hz₀ hn
  have hAt:L (E₁.T z₀+1)=L (E₁.T z₀)+1:=by
    rw [←E₁.per _ hz₀,hEq _ (by simpa using add_mem hz₀ (1:ℤ)),Jp _ hz₀,E₀.per _ (Jm hz₀),hEq _ hz₀]
    ring
  have Lp:∀z∈S h,L (z+1)=L z+1:=by
    have hShift:MapsTo (fun z:ℂ=>z+1) (S h) (S h):=fun z hz=>by simpa using add_mem hz (1:ℤ)
    refine HC.uniq (convex_S h).isPreconnected
      (f:=fun z=>L (z+1)) (g:=fun z=>L z+1)
      (Ld.continuousOn.comp (continuous_id.add continuous_const).continuousOn hShift)
      (Ld.continuousOn.add continuousOn_const) (Lm.comp hShift) ?_ (E₁.m hz₀) hAt
    intro z hz
    rw [Le _ (hShift hz),show Q (L z+1)=Q (L z) by simpa using HC.per (Lm hz) (1:ℤ),Le _ hz]
    simpa using HF.per hz (1:ℤ)
  have Lpi:=actual_H4_complex_deck_one Lp
  refine ⟨Lpi,-n,fun z hz=>?_⟩
  change L (E₁.T z+((-n:ℤ):ℂ))=E₀.T (J z)
  rw [Lpi _ (E₁.m hz),hEq _ hz]
  push_cast
  ring

end GeneralMultibrot.ActualDLRealAttachment
