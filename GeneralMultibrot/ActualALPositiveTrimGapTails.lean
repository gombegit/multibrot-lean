/- Recovery reconstruction: every chosen actual target contour,
INCLUDING the outer contour, is a positive analytic low-strip
height. Literal raw and radial-pulled endpoint neighborhoods. -/
module
public import GeneralMultibrot.ActualPrimitiveOmittedGapChain
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveTrimmedGapTails
open GeneralMultibrot.ActualPrimitiveTrimmedMarking
namespace GeneralMultibrot.ActualALPositiveTrimGapTails
set_option maxHeartbeats 2100000
variable {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)(L Lsmall:LowSystem H)
variable (a:Option (Fin p)→ℝ)(ha:∀i,0≤a i∧a i<L.k i/2)
variable (haSmall:∀i,a i<Lsmall.k i)(hPos:∀i,0<a i)
variable {E:trimmed H L (fun _=>0)≃ₜtrimmed H L a}
variable (hEi:∀x,(E.symm x:ℂ)=radialMap H L a (fun i=>radialPull (a i) (L.k i/2)) x)
def AtPositiveEnd (x:ℂ)(e:Option (Fin p)):Prop:=∃z:ℂ,z.im=a e∧P e z=x

include ha haSmall hPos hEi in
theorem actual_positive_trimmed_endpoint_neighborhood (e:Option (Fin p)){x:ℂ}
    (hx:AtPositiveEnd (P:=P) a x e):
    (∃O:Set ℂ,IsOpen O∧x∈O∧∀z:trimmed H L a,(z:ℂ)∈O→(z:ℂ)∈P e '' S (L.k e))∧
    (∃O:Set ℂ,IsOpen O∧x∈O∧∀z:trimmed H L a,(z:ℂ)∈O→(z:ℂ)∈P e '' S (Lsmall.k e))∧
    ∀ε>0,∃O:Set ℂ,IsOpen O∧x∈O∧∀z:trimmed H L a,(z:ℂ)∈O→(E.symm z:ℂ)∈P e '' S ε:=by
  obtain ⟨z,hz,hzP⟩:=hx
  have hRaw(k:ℝ)(hk:a e<k)(hkH:k≤h e):
      ∃O:Set ℂ,IsOpen O∧x∈O∧∀w:trimmed H L a,(w:ℂ)∈O→(w:ℂ)∈P e '' S k:=by
    have hSub:S k⊆S (h e):=S_mono hkH
    have hzS:z∈S k:=by change z.im∈Ioo 0 k;rw[hz];exact ⟨hPos e,hk⟩
    exact ⟨P e '' S k,image_open (H.af e) (isOpen_S _) hSub,⟨z,hzS,hzP⟩,fun w hw=>hw⟩
  have hLa:a e<L.k e:=(ha e).2.trans (half_lt_self (L.pos _))
  have hLh:L.k e≤h e:=(L.half e).trans (half_le_self (H.pos e).le)
  have hSH:Lsmall.k e≤h e:=(Lsmall.half e).trans (half_le_self (H.pos e).le)
  refine ⟨hRaw _ hLa hLh,hRaw _ (haSmall e) hSH,?_⟩
  intro ε hε
  obtain ⟨O,hOo,hO,hLow⟩:=actual_trim_inverse_contour_neighborhood H L a ha hEi e (hPos e) hz hε
  exact ⟨O,hOo,hzP ▸ hO,hLow⟩
end GeneralMultibrot.ActualALPositiveTrimGapTails
