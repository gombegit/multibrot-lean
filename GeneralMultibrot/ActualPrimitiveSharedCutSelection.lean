/- Actual common-radius physical cutoff for a finite family, not a new metric/model. -/
module
public import GeneralMultibrot.ActualPrimitiveCutSelectionRecovery
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveCutSelectionRecovery
namespace GeneralMultibrot.ActualPrimitiveSharedCutSelection
set_option maxHeartbeats 2600000
variable {ι:Type*}(E:ι→ℂ≃ₜℂ)(B:ι→ℝ)(β:J→ext E)
variable (hB:∀k,1<B k)(hDis:Pairwise (Disjoint on broad E B))
variable (hβ:Continuous β)(i j:ι)(a b:J)(hab:(a:ℝ)≤b)
variable (hL:∀t:J,(t:ℝ)≤a→(β t:ℂ)∈broad E B i)
variable (hR:∀t:J,(b:ℝ)≤t→(β t:ℂ)∈broad E B j)
variable (hLow:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E β i t‖<1+ε)
variable (hHigh:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E β j t‖<1+ε)
include hDis hβ hab hL hR hLow hHigh in
theorem actual_cut_selection_at_radius (ρ:ι→ℝ)(hρ:∀k,1<ρ k∧ρ k≤B k)
    (hMiddle:∀t:J,(t:ℝ)∈Icc (a:ℝ) (b:ℝ)→∀k,ρ k<‖(E k).symm (β t:ℂ)‖):
    ∃l r:J,
      (l:ℝ)<a∧(b:ℝ)<r∧
      ‖qL E β i l‖=ρ i∧‖qL E β j r‖=ρ j∧
      (∀t:J,(t:ℝ)≤l→(β t:ℂ)∈broad E B i)∧
      (∀t:J,(r:ℝ)≤t→(β t:ℂ)∈broad E B j)∧
      (∀t:J,(l:ℝ)≤t→(t:ℝ)≤r→∀k,ρ k≤‖(E k).symm (β t:ℂ)‖)∧
      (∀t:J,(l:ℝ)<t→(t:ℝ)<r→∀k,ρ k<‖(E k).symm (β t:ℂ)‖):=by
  have hLow' :∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E β i t‖<ρ i:=by
    obtain ⟨δ,hδ,hD⟩:=hLow (ρ i-1) (sub_pos.2 (hρ i).1)
    exact ⟨δ,hδ,fun t ht=>by have hh:=hD t ht;linarith⟩
  obtain ⟨l,hla,hl,hLA⟩:=last_cutoff (fun t=>‖qL E β i t‖)
    (qL_cont E β hβ i).norm a (ρ i) (hMiddle a ⟨le_rfl,hab⟩ i) hLow'
  have hHi':∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E β j t‖<ρ j:=by
    obtain ⟨δ,hδ,hD⟩:=hHigh (ρ j-1) (sub_pos.2 (hρ j).1)
    exact ⟨δ,hδ,fun t ht=>by have hh:=hD t ht;linarith⟩
  have hBb:ρ j<‖qR E β j (revJ b)‖:=by simpa [qR] using hMiddle b ⟨hab,le_rfl⟩ j
  obtain ⟨r',hr',hr,hRB⟩:=last_cutoff (fun t=>‖qR E β j t‖)
    (qR_cont E β hβ j).norm (revJ b) (ρ j) hBb hHi'
  let r:=revJ r'
  have hbr:(b:ℝ)<r:=by change (b:ℝ)<1-(r':ℝ);change (r':ℝ)<1-(b:ℝ) at hr';linarith
  have hrEq:‖qL E β j r‖=ρ j:=by simpa [qL,qR,r] using hr
  have hOther(k k':ι)(hkk:k'≠k){t:J}(ht:(β t:ℂ)∈broad E B k):
      ρ k'<‖(E k').symm (β t:ℂ)‖:=by
    by_contra! hn
    exact disjoint_left.1 (hDis hkk)
      ((mem_broad_iff E B k' _).2 (hn.trans (hρ k').2)) ht
  have hTL(t:J)(htl:(l:ℝ)<t)(hta:(t:ℝ)≤a)(k:ι):
      ρ k<‖(E k).symm (β t:ℂ)‖:=by
    by_cases hk:k=i
    · subst k;exact hLA t htl hta
    · exact hOther i k hk (hL t hta)
  have hTR(t:J)(htb:(b:ℝ)≤t)(htr:(t:ℝ)<r)(k:ι):
      ρ k<‖(E k).symm (β t:ℂ)‖:=by
    by_cases hk:k=j
    · subst k
      have hU:(r':ℝ)<revJ t:=by change (r':ℝ)<1-(t:ℝ);change (t:ℝ)<1-(r':ℝ) at htr;linarith
      have hV:(revJ t:ℝ)≤revJ b:=by change 1-(t:ℝ)≤1-(b:ℝ);linarith
      simpa [qR] using hRB (revJ t) hU hV
    · exact hOther j k hk (hR t htb)
  have hStrict(t:J)(htl:(l:ℝ)<t)(htr:(t:ℝ)<r)(k:ι):
      ρ k<‖(E k).symm (β t:ℂ)‖:=by
    by_cases hta:(t:ℝ)≤a
    · exact hTL t htl hta k
    by_cases htb:(b:ℝ)≤t
    · exact hTR t htb htr k
    exact hMiddle t ⟨(lt_of_not_ge hta).le,(lt_of_not_ge htb).le⟩ k
  refine ⟨l,r,hla,hbr,hl,hrEq,
    fun t ht=>hL t (ht.trans hla.le),fun t ht=>hR t (hbr.le.trans ht),?_,hStrict⟩
  intro t htl htr k
  rcases htl.eq_or_lt with he|htl
  · have hE:t=l:=Subtype.ext he.symm
    subst t
    by_cases hk:k=i
    · subst k;exact hl.ge
    · exact (hOther i k hk (hL l hla.le)).le
  rcases htr.eq_or_lt with he|htr
  · have hE:t=r:=Subtype.ext he
    subst t
    by_cases hk:k=j
    · subst k;exact hrEq.ge
    · exact (hOther j k hk (hR r hbr.le)).le
  exact (hStrict t htl htr k).le
section
variable {κ:Type*}[Finite κ](f:κ→J→ext E)(α ω:κ→J)
variable (hf:∀u,Continuous (f u))
include hB hf in
theorem actual_finite_common_radius:
    ∃ρ:ι→ℝ,(∀k,1<ρ k∧ρ k≤B k)∧
      ∀(u:κ)(t:J),(t:ℝ)∈Icc (α u:ℝ) (ω u:ℝ)→∀k,ρ k<‖(E k).symm (f u t:ℂ)‖:=by
  classical
  let C:Set (ext E):=⋃u,f u ''rawTimes (α u) (ω u)
  have hC:IsCompact C:=isCompact_iUnion fun u=>(rawTimes_compact (α u) (ω u)).image (hf u)
  choose ε hε hGap using fun k=>compact_gap E C hC k
  let ρ:ι→ℝ:=fun k=>1+min (ε k) (B k-1)/2
  have hρ(k:ι):1<ρ k∧ρ k≤B k:=by
    have hp:0<min (ε k) (B k-1):=lt_min (hε k) (sub_pos.2 (hB k))
    dsimp [ρ]
    constructor <;> linarith [min_le_right (ε k) (B k-1)]
  refine ⟨ρ,hρ,?_⟩
  intro u t ht k
  have hMem:f u t∈C:=mem_iUnion.2 ⟨u,t,ht,rfl⟩
  have hh:=hGap k (f u t) hMem
  dsimp [ρ]
  linarith [min_le_left (ε k) (B k-1),hε k]
end
end GeneralMultibrot.ActualPrimitiveSharedCutSelection
#print axioms GeneralMultibrot.ActualPrimitiveSharedCutSelection.actual_cut_selection_at_radius
#print axioms GeneralMultibrot.ActualPrimitiveSharedCutSelection.actual_finite_common_radius
