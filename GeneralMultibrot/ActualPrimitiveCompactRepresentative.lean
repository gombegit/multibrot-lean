/-
Exact actual compact center representative theorem. This is the
complete single-arc compactification, not only its radius estimate:
true same raw arc, embedded compact representative, exact endpoints,
proper homotopy on the whole square, and literal broad stubs.
-/
module
public import GeneralMultibrot.ActualPrimitiveCompactSpliceInjective
@[expose] public section
noncomputable section
open Set Topology Metric Function
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceInjective
open GeneralMultibrot.ActualPrimitiveCutSelectionRecovery
namespace GeneralMultibrot.ActualPrimitiveCompactRepresentative
set_option maxHeartbeats 2800000
variable {ι:Type*}(E:ι→ℂ≃ₜℂ)(B:ι→ℝ)(β:J→ext E)
variable (i j:ι)(a b:J)(hab:(a:ℝ)≤b)
variable (hB:∀k,1<B k)(hDis:Pairwise (Disjoint on broad E B))
variable (hβ:Continuous β)(hβI:Injective β)
variable (hL:∀t:J,(t:ℝ)≤a→(β t:ℂ)∈broad E B i)
variable (hR:∀t:J,(b:ℝ)≤t→(β t:ℂ)∈broad E B j)
variable (hLow:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E β i t‖<1+ε)
variable (hHigh:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E β j t‖<1+ε)

structure Representative where
  compact:C(I₀,ℂ)
  injective:Injective compact
  start:compact 0∈disk E i
  finish:compact 1∈disk E j
  interior:∀t:I₀,t≠0→t≠1→compact t∈ext E
  exactRaw:∀t:J,(t:ℝ)∈Icc (a:ℝ) (b:ℝ)→compact (clos t)=(β t:ℂ)
  startBroad:∀t:I₀,(t:ℝ)≤a→compact t∈broad E B i
  finishBroad:∀t:I₀,(b:ℝ)≤t→compact t∈broad E B j
  H:I₀×J→ext E
  proper:IsProperMap H
  startHom:∀t:J,H (0,t)=β t
  finishHom:∀t:J,(H (1,t):ℂ)=compact (clos t)
  fixedRaw:∀(s:I₀)(t:J),(t:ℝ)∈Icc (a:ℝ) (b:ℝ)→H (s,t)=β t

include hab hB hDis hβ hβI hL hR hLow hHigh in
theorem actual_compact_representative:
    Nonempty (Representative E B β i j a b):=by
  obtain ⟨ρ,l,r,hρ,hla,hbr,hl,hr,hLb,hRb,hMid,hStrict⟩:=
    actual_cut_selection E B β hB hDis hβ i j a b hab hL hR hLow hHigh
  have hlr:(l:ℝ)<r:=hla.trans (hab.trans_lt hbr)
  let f:=path E B ρ β i j l r hlr hρ hl hr hβ
  have hEnds:=value_endpoints E B ρ β i j l r hlr hρ hl hr
  have hInt:∀t:I₀,t≠0→t≠1→f t∈ext E:=fun t h0 h1=>
    value_interior E B ρ β i j l r hlr hρ hB hDis hl hr hLb hRb h0 h1
  have hInj:Injective f:=actual_value_injective E B ρ β i j l r hlr hρ hDis hl hr hβI hMid
  have hExact(t:J)(ht:(t:ℝ)∈Icc (a:ℝ) (b:ℝ)):f (clos t)=(β t:ℂ):=
    value_middle E B ρ β i j l r hlr hρ hl ⟨hla.le.trans ht.1,ht.2.trans hbr.le⟩
  have hLeft(t:I₀)(ht:(t:ℝ)≤a):f t∈broad E B i:=by
    by_cases htl:(t:ℝ)<l
    · exact (mem_broad_iff E B i _).2 ((strict_left E B ρ β i j l r hlr hρ htl).le.trans (hρ _).2)
    · have htr:(t:ℝ)≤r:=ht.trans (hab.trans hbr.le)
      let v:=inJ l r t ⟨le_of_not_gt htl,htr⟩
      have hEq:f t=(β v:ℂ):=valM E B ρ β i j l r hlr hρ hl ⟨le_of_not_gt htl,htr⟩
      rw [hEq]
      exact hL _ ht
  have hRight(t:I₀)(ht:(b:ℝ)≤t):f t∈broad E B j:=by
    by_cases htr:(r:ℝ)<t
    · exact (mem_broad_iff E B j _).2 ((strict_right E B ρ β i j l r hlr hρ htr).le.trans (hρ _).2)
    · have htl:(l:ℝ)≤t:=hla.le.trans (hab.trans ht)
      let v:=inJ l r t ⟨htl,le_of_not_gt htr⟩
      have hEq:f t=(β v:ℂ):=valM E B ρ β i j l r hlr hρ hl ⟨htl,le_of_not_gt htr⟩
      rw [hEq]
      exact hR _ ht
  obtain ⟨H,hH,h0,h1,hM⟩:=actual_compact_radial_class E B ρ β i j l r hlr hρ hB hDis hl hr hβ hLb hRb hLow hHigh
  refine ⟨⟨f,hInj,hEnds.1,hEnds.2,hInt,hExact,hLeft,hRight,H,hH,h0,h1,?_⟩⟩
  exact fun s t ht=>hM s t ⟨hla.le.trans ht.1,ht.2.trans hbr.le⟩
end GeneralMultibrot.ActualPrimitiveCompactRepresentative
#print axioms GeneralMultibrot.ActualPrimitiveCompactRepresentative.actual_compact_representative
