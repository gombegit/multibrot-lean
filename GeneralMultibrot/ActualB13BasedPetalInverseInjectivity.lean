/- Actual local one-hole injection of the cross-phase inverse lift.
No global injectivity of the ambient multi-hole universal cover or
of the folded filled projection is required. Reconstructed source. -/
module
public import GeneralMultibrot.ActualBasedPetalMark
public import GeneralMultibrot.ActualDLNestedRingLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualDLRealAttachment
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2800000
local notation "𝔻" => ball (0:ℂ) 1

/-- The actual lift of a based physical one-hole ring is injective
even when the chosen global end is the universal cover of a multiply
punctured surface. Its deck-shift coordinates are exactly those of
the already chosen BasedPetalMark. -/
theorem actual_based_petal_ring_lift_injective {Y Q K:Set ℂ}
    {p P:ℂ→ℂ}{h:ℝ}(M:BasedPetalMark Y Q K p P h):
    let U:=M.L.T'∘M.R.T
    DifferentiableOn ℂ U (S M.A.h)∧MapsTo U (S M.A.h) 𝔻∧
      InjOn U (S M.A.h)∧(∀z∈S M.A.h,p (U z)=M.A.P z)∧
      U M.a=0∧∀j:ℤ,U (M.a+j)=M.L.T' (M.L.T 0+j):=by
  intro U
  have hUd:DifferentiableOn ℂ U (S M.A.h):=M.L.diff'.comp M.R.d M.R.m
  have hUm:MapsTo U (S M.A.h) 𝔻:=M.L.maps'.comp M.R.m
  have hUP:∀z∈S M.A.h,p (U z)=M.A.P z:=by
    intro z hz
    change p (M.L.T' (M.R.T z))=M.A.P z
    rw[←M.L.proj _ (M.L.maps' (M.R.m hz)),M.L.right _ (M.R.m hz),M.R.c _ hz]
    rfl
  have hUi:InjOn U (S M.A.h):=by
    intro z hz w hw he
    obtain ⟨j,hj⟩:=M.A.fibers z hz w hw ((hUP _ hz).symm.trans ((congrArg p he).trans (hUP _ hw)))
    have hEq:M.R.T w=M.R.T z:=by
      change M.L.T' (M.R.T z)=M.L.T' (M.R.T w) at he
      rw[←M.L.right _ (M.R.m hw),←he,M.L.right _ (M.R.m hz)]
    have ht:M.R.T w=M.R.T z+j:=by rw[hj,actual_nested_lift_period_int M.R.per z hz j]
    have hj0:(j:ℂ)=0:=by rw[hEq] at ht;linear_combination -ht
    have hj0':j=0:=by exact_mod_cast hj0
    simpa[hj0'] using hj.symm
  have hPin:U M.a=0:=M.pin
  refine ⟨hUd,hUm,hUi,hUP,hPin,?_⟩
  intro j
  have he:M.R.T M.a=M.L.T 0:=by
    rw[←M.L.right _ (M.R.m M.ma),M.pin]
  change M.L.T' (M.R.T (M.a+j))=M.L.T' (M.L.T 0+j)
  rw[actual_nested_lift_period_int M.R.per M.a M.ma j,he]

/-- A genuine degree-one ring transport is injective. -/
theorem actual_one_hole_transport_injective {U V K L:Set ℂ}
    (A:RingCoordinates U K)(B:RingCoordinates V L){σ:ℂ→ℂ}
    (hσ:InjOn σ (U\K))(E:EndTransport A.P B.P σ A.h B.h):
    InjOn E.T (S A.h):=by
  intro z hz w hw he
  have hp:σ (A.P z)=σ (A.P w):=by rw[←E.c _ hz,←E.c _ hw,he]
  obtain ⟨j,hj⟩:=A.fibers z hz w hw (hσ (A.chart.af.maps hz) (A.chart.af.maps hw) hp)
  have ht:E.T w=E.T z+j:=by rw[hj,actual_nested_lift_period_int E.per z hz j]
  have hj0:(j:ℂ)=0:=by rw[←he] at ht;linear_combination -ht
  have hj0':j=0:=by exact_mod_cast hj0
  simpa[hj0'] using hj.symm

/-- Suppose the actual cross-phase inverse Kmap has the correct
physical projection on one lifted petal ring. Then Kmap is injective
on that *same component*, not on arbitrary points of the disk.
The one-hole comparison is anchored at zero and thus determines one
single integer normalization of the two genuine ring lifts. -/
theorem actual_based_inverse_injective_on_one_petal
    {Y₀ Q₀ K₀ Y₁ Q₁ K₁:Set ℂ}{p₀ P₀ p₁ P₁:ℂ→ℂ}{h₀ h₁:ℝ}
    (M₀:BasedPetalMark Y₀ Q₀ K₀ p₀ P₀ h₀)
    (M₁:BasedPetalMark Y₁ Q₁ K₁ p₁ P₁ h₁)
    (hp₀:Univ Y₀ p₀){σ Kmap:ℂ→ℂ}
    (hσ:InjOn σ (M₁.W\K₁))
    (E:EndTransport M₁.A.P M₀.A.P σ M₁.A.h M₀.A.h)
    (hKd:DifferentiableOn ℂ Kmap 𝔻)(hKm:MapsTo Kmap 𝔻 𝔻)(hK0:Kmap 0=0)
    (hAnchor:σ (p₁ 0)=p₀ 0)
    (hProj:∀z∈S M₁.A.h,p₀ (Kmap (M₁.L.T' (M₁.R.T z)))=σ (M₁.A.P z)):
    InjOn Kmap ((M₁.L.T'∘M₁.R.T) '' S M₁.A.h):=by
  let U:=M₀.L.T'∘M₀.R.T
  let V:=M₁.L.T'∘M₁.R.T
  obtain ⟨hUd,hUm,hUi,hUP,hU0,_⟩:=actual_based_petal_ring_lift_injective M₀
  obtain ⟨hVd,hVm,hVi,hVP,hV0,_⟩:=actual_based_petal_ring_lift_injective M₁
  have hEq:M₀.A.P (E.T M₁.a)=M₀.A.P M₀.a:=by rw[E.c _ M₁.ma,M₁.pa,hAnchor,M₀.pa]
  obtain ⟨j,hj⟩:=M₀.A.fibers _ (E.m M₁.ma) _ M₀.ma hEq
  let J:=fun z:ℂ=>E.T z+j
  have hJd:DifferentiableOn ℂ J (S M₁.A.h):=E.d.add_const _
  have hJm:MapsTo J (S M₁.A.h) (S M₀.A.h):=fun z hz=>add_mem (E.m hz) j
  have hJi:InjOn J (S M₁.A.h):=fun z hz w hw he=>actual_one_hole_transport_injective M₁.A M₀.A hσ E hz hw
    (add_right_cancel he)
  have hJP:∀z∈S M₁.A.h,M₀.A.P (J z)=σ (M₁.A.P z):=by
    intro z hz
    change M₀.A.P (E.T z+j)=σ (M₁.A.P z)
    rw[M₀.A.chart.af.per (E.m hz) j,E.c _ hz]
  have hMatch:EqOn (Kmap∘V) (U∘J) (S M₁.A.h):=by
    refine local_lift_eq (convex_S _).isPreconnected
      (hKd.continuousOn.comp hVd.continuousOn hVm)
      (hUd.continuousOn.comp hJd.continuousOn hJm)
      (fun z hz=>hp₀.inj_near (mem_ball_zero_iff.1 (hKm (hVm hz)))) ?_ M₁.ma ?_
    · intro z hz
      change p₀ (Kmap (V z))=p₀ (U (J z))
      exact (hProj z hz).trans ((hUP (J z) (hJm hz)).trans (hJP z hz)).symm
    · change Kmap (V M₁.a)=U (J M₁.a)
      have hV : V M₁.a = 0 := hV0
      have hU : U M₀.a = 0 := hU0
      rw[hV,hK0,show J M₁.a=M₀.a from hj.symm,hU]
  rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ he
  have hEq':J z=J w:=hUi (hJm hz) (hJm hw) ((hMatch hz).symm.trans (he.trans (hMatch hw)))
  rw[hJi hz hw hEq']

end GeneralMultibrot.ActualNormalizedFilledEnd
