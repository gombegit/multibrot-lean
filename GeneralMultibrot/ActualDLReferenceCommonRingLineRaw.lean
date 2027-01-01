/- In the COMMON original one-hole ring the physical cyclic
fiber and genuine degree-one sewn transport automatically
supply the exact initial source lift anchor. No extra chosen
deck matching is a hypothesis of the final old-line theorem. -/
module
public import GeneralMultibrot.ActualDLReferenceGlobalAttachedLineRaw
public import GeneralMultibrot.ActualDLH4LocalInclusionAlignment

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1600000

theorem actual_H4_common_ring_exact_attachment_line_raw {U K T V B₀:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(A:RingCoordinates U K)
    (R:ReflectedOrdinaryEnd A.theta A.P A.h)
    (B:PhysicalAttachment T K (U\K))(Ao:RingCoordinates V B₀)
    {rho:ℂ → ℂ}(E:EndTransport A.P Ao.P rho A.h Ao.h)
    {v a:ℂ}(hv:v∈B.B∩(T\K))
    (Γ:Path B.p a)(Λ:Path v a)
    (hΓ:∀t:I,0<t → Γ t∈B.B)(hΛ:∀t:I,Λ t∈B.B)
    {u:ℝ}{γ:I→ℂ}(γc:ContinuousOn γ (Ioc (0:I) 1))
    (hγL:Tendsto (fun t:ℝ=>γ (Set.projIcc 0 1 zero_le_one t)) (𝓝[>] (0:ℝ)) (𝓝 (u:ℂ)))
    {lp:I → ℂ}(lpc:ContinuousOn lp (Ioc (0:I) 1))
    (hγ:∀t:I,0<t → γ t∈S Ao.h ∧ Ao.P (γ t)=rho (Γ t))
    (hlp:∀t:I,0<t → lp t∈S Ao.h ∧ Ao.P (lp t)=rho (Λ t))
    (hPin:γ 1=lp 1):
    ∃x:ℝ,∃w:ℂ,E.k x=u ∧ MixedContactLabel (T:=T) A R x w∧
      A.P w=v ∧ w∈S A.h ∧ Tendsto (fun t:ℝ=>lp (Set.projIcc 0 1 zero_le_one t))
        (𝓝[>] (0:ℝ)) (𝓝 (E.T w)):=by
  obtain ⟨z,hz,hP⟩:=A.chart.af.surj _ (B.m (hΛ 1))
  have hE:Ao.P (E.T z)=Ao.P (lp 1):=by rw [E.c _ hz,hP,(hlp _ (by norm_num)).2]
  obtain ⟨n,hn⟩:=Ao.fibers _ (E.m hz) _ (hlp _ (by norm_num)).1 hE
  let w:=z+n
  have hw:w∈S A.h:=add_mem hz n
  have hPw:A.P w=Λ 1:=(A.chart.af.per hz n).trans hP
  have hSeed:E.T w=lp 1:=by rw [show w=z+n from rfl,actual_H4_complex_deck_one E.per _ hz];exact hn.symm
  exact actual_H4_global_reference_attachment_line_raw hU hK A R B Ao.chart.af E hv Γ Λ hΓ hΛ γc hγL
    lpc hγ hlp hPin (by norm_num:0<(1:I)) hw hPw hSeed

end GeneralMultibrot.ActualDLRealAttachment
