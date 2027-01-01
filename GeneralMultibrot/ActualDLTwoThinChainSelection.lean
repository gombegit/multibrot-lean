/-
Select the two genuine thin full inverse components at q and
2q from the actual middle-chain theorem. Their return depth
is exactly the SAME long s at both indices, and both entire
pairs of adjacent fat petals lie on their distinct true
attachment sides. No absolute-period factor is inserted.
-/
module
public import GeneralMultibrot.ActualDLContextDeeperThinChain
public import GeneralMultibrot.ActualDLPhysicalNoSpiralRegistry
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLPreimageAttachment
open GeneralMultibrot.ActualDLPhysicalNoSpiralRegistry
namespace GeneralMultibrot.ActualDLTwoThinChainSelection
set_option maxHeartbeats 1600000

def fatIndex (q:ℕ):Fin 4→ℕ:=![q-1,q+1,2*q-1,2*q+1]
def thinIndex (q:ℕ):Fin 2→ℕ:=![q,2*q]

/-- The two exact middle inverse obstacles at a common selected
long relative return, with all four actual neighbours retained
on the distinct physical sides. -/
theorem actual_two_thin_chain_selection {d p q s:ℕ}{hd:2≤d}{c y:ℂ}
    (hq:2≤q)(hs:q∣s)(hs₀:2*q<s)
    {Q:Set ℂ}(P:ℕ→Set ℂ)
    (hDis:∀u v,u+2≤v→Disjoint (P u) (P v))
    (hThin:∀k t:ℕ,0<k→0<t→
      ∃W:Set ℂ,W⊆P t∧IsCompact W∧IsConnected W∧IsPreconnected Wᶜ∧W.Nontrivial∧
        AttachedMarked hd c y W∧
        (∀z∈W,W=connectedComponentIn (((criticalIter d c)^[p*(t+q*k)])⁻¹'Q) z)∧
        ∃S T:RaySector hd c,S.x≠T.x∧S.x∈W∧T.x∈W∧P (t-1)⊆S.reg∧P (t+1)⊆T.reg∧
          Disjoint W S.reg∧Disjoint W T.reg∧closure S.reg∩W={S.x}∧closure T.reg∩W={T.x}∧
          Disjoint (P (t-1)) W∧Disjoint (P (t+1)) W):
    ∃E:Fin 2→Set ℂ,
      (∀i,E i⊆P (thinIndex q i)∧IsCompact (E i)∧IsConnected (E i)∧IsPreconnected (E i)ᶜ∧(E i).Nontrivial∧
        AttachedMarked hd c y (E i)∧∀z∈E i,E i=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'Q) z)∧
      Disjoint (E 0) (E 1)∧
      (∀W:Set ℂ,(∀i:Fin 4,P (fatIndex q i)⊆W)→
        ∀i:Fin 2,Nonempty (ThinPhysicalContacts hd c W (E i) (fun j=>P (fatIndex q j)))):=by
  classical
  obtain ⟨v,hv⟩:=hs
  have hv₂:2<v:=by
    by_contra! h
    have hh:=Nat.mul_le_mul_left q h
    rw[←hv,Nat.mul_comm q 2] at hh
    omega
  have hp₀:q+q*(v-1)=s:=by
    rw[Nat.mul_sub,Nat.mul_one,←hv];omega
  have hp₁:2*q+q*(v-2)=s:=by
    rw[Nat.mul_sub,←hv,Nat.mul_comm q 2];omega
  obtain ⟨E₀,hE₀,hE₀c,hE₀p,hE₀f,hE₀n,hE₀a,hE₀comp,S₀,T₀,hST₀,hS₀,hT₀,hS₀reg,hT₀reg,hDS₀,hDT₀,hCS₀,hCT₀,_,_⟩:=
    hThin (v-1) q (by omega) (by omega)
  obtain ⟨E₁,hE₁,hE₁c,hE₁p,hE₁f,hE₁n,hE₁a,hE₁comp,S₁,T₁,hST₁,hS₁,hT₁,hS₁reg,hT₁reg,hDS₁,hDT₁,hCS₁,hCT₁,_,_⟩:=
    hThin (v-2) (2*q) (by omega) (by omega)
  let E:Fin 2→Set ℂ:=![E₀,E₁]
  have hComp₀:∀z∈E₀,E₀=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'Q) z:=by simpa only[hp₀] using hE₀comp
  have hComp₁:∀z∈E₁,E₁=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'Q) z:=by simpa only[hp₁] using hE₁comp
  refine ⟨E,?_,(hDis q (2*q) (by omega)).mono hE₀ hE₁,?_⟩
  · intro i
    fin_cases i
    · exact ⟨hE₀,hE₀c,hE₀p,hE₀f,hE₀n,hE₀a,hComp₀⟩
    · exact ⟨hE₁,hE₁c,hE₁p,hE₁f,hE₁n,hE₁a,hComp₁⟩
  · intro W hW i
    fin_cases i
    · exact ⟨⟨0,1,hW 0,hW 1,S₀,T₀,hS₀,hT₀,hST₀,hDS₀,hDT₀,hCS₀,hCT₀,hS₀reg,hT₀reg⟩⟩
    · exact ⟨⟨2,3,hW 2,hW 3,S₁,T₁,hS₁,hT₁,hST₁,hDS₁,hDT₁,hCS₁,hCT₁,hS₁reg,hT₁reg⟩⟩

end GeneralMultibrot.ActualDLTwoThinChainSelection
