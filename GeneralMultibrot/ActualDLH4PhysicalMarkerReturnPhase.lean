/- Actual marker return phase through the genuine sewn degree
cover. A physical source ray is lifted through the SAME local
original/embedded cap chart. Its returned ordinary limit in a
COMMON original physical target ring is exactly the sewn real
return mark transported through Es, so congruence of returns
follows with the true integer deck law, no affine-angle assumption. -/
module
public import GeneralMultibrot.ActualDLH4PhysicalReturnBand
public import GeneralMultibrot.CanonicalActualMarkRayCoverTransport
public import GeneralMultibrot.ActualPeriodicPhysicalFullTower
@[expose] public section
open Set Function Filter Topology Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualPeriodicPhysicalFullTower
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1550000
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_H4_physical_marker_return_phase {X T U E V K W B:Set ℂ}
    (A:RingCoordinates X T)(D:RingCoordinates U E)(C:RingCoordinates V K)(Ao:RingCoordinates W B)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(Ro:ReflectedOrdinaryEnd Ao.theta Ao.P Ao.h)
    {H rho f F:ℂ→ℂ}(Esl:EndTransport A.P D.P H A.h D.h)(Es:EndTransport C.P Ao.P rho C.h Ao.h)
    {e:ℕ}(R:ActualWaveReturnCover D C f e)
    (hX:IsOpen X)(hT:IsCompact T)
    {γ:ℝ→ℂ}(γc:ContinuousOn γ Ipar)(γm:MapsTo γ Ipar (X\T))
    {x:ℝ}(hOrd:Tendsto (A.theta∘γ) (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase x)))
    (hComm:∀ᶠ t:ℝ in 𝓝[>] 0,rho (f (H (γ t)))=F (γ t)):
    Tendsto (Ao.theta∘F∘γ) (𝓝[>] (0:ℝ)) (𝓝 (Ro.axisPhase (Es.k (R.ν (Esl.k x))))):=by
  obtain ⟨ξ,ξc,ξm,ξP,ξL⟩:=actual_fine_gap_lift_from_ordinary_mark A.exteriorPair (hX.sdiff hT.isClosed)
    (fun _ hz=>hz.2) A.chart.af RA x γc γm hOrd
  have hE:∀u:ℝ,Tendsto Esl.T (𝓝[S A.h] (u:ℂ)) (𝓝[S D.h] (Esl.k u:ℂ)):=fun u=>
    tendsto_nhdsWithin_iff.2 ⟨Esl.low u,eventually_mem_nhdsWithin.mono Esl.m⟩
  have hR:∀u:ℝ,Tendsto R.F (𝓝[S D.h] (u:ℂ)) (𝓝[S C.h] (R.ν u:ℂ)):=fun u=>
    tendsto_nhdsWithin_iff.2 ⟨R.νL u,eventually_mem_nhdsWithin.mono R.Fm⟩
  let z:=Es.T∘R.F∘Esl.T∘ξ
  have hzL:Tendsto z (𝓝[>] (0:ℝ)) (𝓝[S Ao.h] (Es.k (R.ν (Esl.k x)):ℂ)):=by
    refine tendsto_nhdsWithin_iff.2 ⟨(Es.low _).comp ((hR _).comp ((hE _).comp ξL)),?_⟩
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact Es.m (R.Fm (Esl.m (ξm ht)))
  have hPhase:=(actual_reflected_general_phase Ro (Es.k (R.ν (Esl.k x)))).comp hzL
  apply hPhase.congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos,hComm] with t ht hc
  change Ao.theta (Ao.P (Es.T (R.F (Esl.T (ξ t)))))=Ao.theta (F (γ t))
  rw [Es.c _ (R.Fm (Esl.m (ξm ht))),R.Fe _ (Esl.m (ξm ht)),Esl.c _ (ξm ht),ξP _ ht,hc]

theorem actual_H4_marker_return_congruent {D K:ℂ→ℂ}{h:ℝ}(R:ReflectedOrdinaryEnd D K h)
    {E:ℝ→ℝ}(hE:StrictMono E)(hEp:∀x,E (x+1)=E x+1)
    {u v:ℝ}(hEq:R.axisPhase (E u)=R.axisPhase (E v)):∃n:ℤ,v=u+n:=by
  obtain ⟨n,hn⟩:=R.axisPhase_fibers.1 hEq
  have hP:∀x:ℝ,∀n:ℤ,E (x+n)=E x+n:=fun x n=>by
    simpa using actual_real_return_integer_period (D:=1) (ν:=E) (by simpa using hEp) x n
  exact ⟨n,hE.injective (by rw [hP,hn])⟩

/-- The needed physical germ commutation follows from the literal
actual MarkedReturn and QH=id on the actual source small cap. -/
theorem actual_H4_physical_marker_return_phase_filled {Y Y' K K' X T B W:Set ℂ}
    (A₀:FilledEnd Y K)(A₁:FilledEnd Y' K')
    {F:ℂ→ℂ}{e:ℕ}(G:MarkedReturn A₀ A₁ F e)
    (A:RingCoordinates X T)(D:RingCoordinates A₀.D (A₀.H ''T))
    (C:RingCoordinates A₁.D (A₁.H ''B))(Ao:RingCoordinates W B)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(Ro:ReflectedOrdinaryEnd Ao.theta Ao.P Ao.h)
    (Esl:EndTransport A.P D.P A₀.H A.h D.h)(Es:EndTransport C.P Ao.P A₁.Q C.h Ao.h)
    {n:ℕ}(R:ActualWaveReturnCover D C G.G n)
    (hX:IsOpen X)(hT:IsCompact T)(hXV:X⊆A₀.V)
    {γ:ℝ→ℂ}(γc:ContinuousOn γ Ipar)(γm:MapsTo γ Ipar (X\T))
    {x:ℝ}(hOrd:Tendsto (A.theta∘γ) (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase x))):
    Tendsto (Ao.theta∘F∘γ) (𝓝[>] (0:ℝ)) (𝓝 (Ro.axisPhase (Es.k (R.ν (Esl.k x))))):=by
  apply actual_H4_physical_marker_return_phase A D C Ao RA Ro Esl Es R hX hT γc γm hOrd
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  have hIn:γ t∈A₀.V:=hXV (γm ht).1
  have hD:A₀.H (γ t)∈A₀.D:=A₀.HV (mem_image_of_mem _ hIn)
  have he:A₀.Q (A₀.H (γ t))=γ t:=A₀.QH hIn
  rw [G.rel _ hD,he]

end GeneralMultibrot.ActualDLRealAttachment
