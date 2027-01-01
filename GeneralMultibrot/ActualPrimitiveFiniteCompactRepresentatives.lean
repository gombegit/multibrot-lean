/- Finite simultaneous compact representative recovery: exact raw blocks, true proper homotopy, and pairwise disjoint entire compact supports. -/
module
public import GeneralMultibrot.ActualPrimitiveCompactRepresentative
public import GeneralMultibrot.ActualPrimitiveSharedCutSelection
public import GeneralMultibrot.ActualPrimitiveSpliceSupportDisjoint
@[expose] public section
noncomputable section
open Set Topology Metric Function
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceInjective
open GeneralMultibrot.ActualPrimitiveCutSelectionRecovery
open GeneralMultibrot.ActualPrimitiveCompactRepresentative
open GeneralMultibrot.ActualPrimitiveSharedCutSelection
open GeneralMultibrot.ActualPrimitiveSpliceSupportDisjoint
namespace GeneralMultibrot.ActualPrimitiveFiniteCompactRepresentatives
set_option maxHeartbeats 2800000
variable {ι:Type*}(E:ι→ℂ≃ₜℂ)(B:ι→ℝ)(β:J→ext E)
variable (i j:ι)(a b:J)(hab:(a:ℝ)≤b)
variable (hB:∀k,1<B k)(hDis:Pairwise (Disjoint on broad E B))
variable (hβ:Continuous β)(hβI:Injective β)
variable (hL:∀t:J,(t:ℝ)≤a→(β t:ℂ)∈broad E B i)
variable (hR:∀t:J,(b:ℝ)≤t→(β t:ℂ)∈broad E B j)
variable (hLow:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E β i t‖<1+ε)
variable (hHigh:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E β j t‖<1+ε)


include hab hB hDis hβ hβI hL hR hLow hHigh in
theorem actual_representative_at_cut(ρ:ι→ℝ)(l r:J)
    (hρ:∀k,1<ρ k∧ρ k≤B k)(hla:(l:ℝ)<a)(hbr:(b:ℝ)<r)
    (hl:‖qL E β i l‖=ρ i)(hr:‖qL E β j r‖=ρ j)
    (hLb:∀t:J,(t:ℝ)≤l→(β t:ℂ)∈broad E B i)
    (hRb:∀t:J,(r:ℝ)≤t→(β t:ℂ)∈broad E B j)
    (hMid:∀t:J,(l:ℝ)≤t→(t:ℝ)≤r→∀k,ρ k≤‖(E k).symm (β t:ℂ)‖):
    ∃P:Representative E B β i j a b,
      ∀t:I₀,Middle E ρ β (P.compact t)∨Spoke E ρ β (P.compact t):=by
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
  refine ⟨⟨f,hInj,hEnds.1,hEnds.2,hInt,hExact,hLeft,hRight,H,hH,h0,h1,?_⟩,?_⟩
  · exact fun s t ht=>hM s t ⟨hla.le.trans ht.1,ht.2.trans hbr.le⟩
  · intro t
    exact actual_splice_support E B ρ hρ β i j l r hlr hl hr hMid t

section
variable {κ:Type*}[Finite κ]
variable (g:κ→J→ext E)(left right:κ→ι)(a' b':κ→J)
variable (hab':∀u,(a' u:ℝ)≤b' u)
variable (hg:∀u,Continuous (g u))(hgi:∀u,Injective (g u))
variable (hgd:Pairwise (Disjoint on fun u=>range (g u)))
variable (hL':∀(u:κ)(t:J),(t:ℝ)≤a' u→(g u t:ℂ)∈broad E B (left u))
variable (hR':∀(u:κ)(t:J),(b' u:ℝ)≤t→(g u t:ℂ)∈broad E B (right u))
variable (hLow':∀(u:κ)(ε:ℝ),0<ε→∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E (g u) (left u) t‖<1+ε)
variable (hHigh':∀(u:κ)(ε:ℝ),0<ε→∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E (g u) (right u) t‖<1+ε)
include hB hDis hab' hg hgi hgd hL' hR' hLow' hHigh' in
theorem actual_finite_compact_representatives:
    ∃P:∀u,Representative E B (g u) (left u) (right u) (a' u) (b' u),
      Pairwise (Disjoint on fun u=>range (P u).compact):=by
  classical
  obtain ⟨ρ,hρ,hCommon⟩:=actual_finite_common_radius E B hB g a' b' hg
  have hRep(u:κ):∃P:Representative E B (g u) (left u) (right u) (a' u) (b' u),
      ∀t:I₀,Middle E ρ (g u) (P.compact t)∨Spoke E ρ (g u) (P.compact t):=by
    obtain ⟨l,r,hla,hbr,hl,hr,hLb,hRb,hMid,_⟩:=
      actual_cut_selection_at_radius E B (g u) hDis (hg u) (left u) (right u) (a' u) (b' u)
        (hab' u) (hL' u) (hR' u) (hLow' u) (hHigh' u) ρ hρ (hCommon u)
    exact actual_representative_at_cut E B (g u) (left u) (right u) (a' u) (b' u)
      (hab' u) hB hDis (hg u) (hgi u) (hL' u) (hR' u) (hLow' u) (hHigh' u)
      ρ l r hρ hla hbr hl hr hLb hRb hMid
  choose P hP using hRep
  refine ⟨P,?_⟩
  intro u v huv
  exact actual_splice_disjoint_of_support E B ρ hρ hDis (hgd huv) (hP u) (hP v)
end
end GeneralMultibrot.ActualPrimitiveFiniteCompactRepresentatives
#print axioms GeneralMultibrot.ActualPrimitiveFiniteCompactRepresentatives.actual_representative_at_cut
#print axioms GeneralMultibrot.ActualPrimitiveFiniteCompactRepresentatives.actual_finite_compact_representatives
