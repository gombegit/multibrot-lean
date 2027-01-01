/-
The four genuine fat obstacles of the long-depth DL prefix
lie inside the actual periodic expanded physical child, not
an abstract model or a globally reselected preimage. The full
true earlier physical component is contained in the old parent
petal, allowing closed-window transfer. All four prescribed test
sets and their attachment geometry follow from one actual fat
bundle and its complete relative inverse components.
Source-only pending kernel revalidation.
-/
module
public import GeneralMultibrot.ActualDLOriginalFatStagePacket
public import GeneralMultibrot.ActualDLContextPeriodicPhaseData
public import GeneralMultibrot.ActualDLContextChildBushImage
public import GeneralMultibrot.ActualDLPhysicalFiniteFatPrefixGeometry
public import GeneralMultibrot.ActualDLNestedFatTerminal
@[expose] public section
noncomputable section
open Set Function Topology Complex Bornology
open GeneralMultibrot GeneralMultibrot.ActualDLContextFatBundle
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLContextChildBushImage
open GeneralMultibrot.ActualDLContextPeriodicPhaseData GeneralMultibrot.ActualDLPhysicalFatPrefixGeometry
open GeneralMultibrot.ActualDLSewnFatPrefixGeometry GeneralMultibrot.ActualDLNestedFatTerminal
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLPhysicalFatComponents
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualLittlePhaseHomeomorph
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualDLPhysicalFatWindowContacts
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The full actual periodic inverse component lies in its actual
old petal, and EVERY fat test piece up to depth s lies in that
same full selected compact component. -/
theorem actual_original_fat_pieces_in_selected
    {d p q:ℕ}{hd:2≤d}{c:ℂ}{O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    (F:OriginalFatStagePacket (hd:=hd) O N)(k:Fin p)(s:ℕ)
    {Ephys:Set ℂ}{x:ℂ}
    (hE:Ephys=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'actualFlower N.L k) x)
    (hBase:actualFlower N.L k⊆Ephys)(hEn:Ephys.Nonempty):
    Ephys⊆(F.C k).K∧∀t≤s,(F.C k).H.symm ''(F.fat k).R t⊆Ephys:=by
  let C:=F.C k
  let B:=F.fat k
  let f:=criticalIter d c
  let R:=fun t:ℕ=>C.H.symm ''B.R t
  let P:=actualFlower N.L k
  let Q:=fun j:ℕ=>targetPetal C N j
  let G:ℂ→ℂ:=f^[p*s]
  let M:=⋃j:Fin q,(criticalIter d F.a)^[j.val] ''littleFill F.L.L
  have hCi:C.i=k:=(F.ctx k).2.2.2
  have hQsub(j:ℕ):Q j⊆P:=by
    let u:=q-1+j
    let a:Fin q:=⟨u%q,Nat.mod_lt _ C.hq⟩
    have hRet:=actual_return_image_little_fill hd N.L N.component N.connected N.bounded N.zero
    have he:u*p+k.val+1=a.val*p+k.val+1+(p*q)*(u/q):=by
      dsimp[a]
      have h:=Nat.mod_add_div u q
      conv_lhs=>rw[←h]
      ring
    intro z hz
    change z∈f^[u*p+C.i.val+1] ''littleFill N.L at hz
    rw [hCi,he,iterate_add,image_comp,actual_return_cycle_image N.L hRet] at hz
    exact mem_iUnion.2 ⟨a,hz⟩
  have hBQ:P=⋃j:Fin q,Q j.val:=by
    have H:=(actual_context_child_bush_image C N F.L.L (fun j=>(B.physicalQ j).2.2.2.2.2)).1
    rw [show P=actualFlower N.L C.i by rw[hCi]]
    exact H
  have hPK:P⊆C.K:=by
    rw [hBQ]
    exact iUnion_subset (fun j=>(B.physicalQ j).2.2.2.2.1)
  have hImg:C.H ''P=M:=by rw [show P=actualFlower N.L C.i by rw[hCi]];exact B.bushImage
  have hPzero:R 0⊆P:=by
    intro z hz
    have hHz:C.H z∈M:=by
      obtain ⟨w,hw,rfl⟩:=hz
      rw [B.Rzero] at hw
      rw [C.H.apply_symm_apply]
      exact mem_iUnion.2 ⟨⟨0,C.hq⟩,by simpa using hw⟩
    obtain ⟨v,hv,he⟩:=hImg.symm ▸ hHz
    exact C.H.injective he ▸ hv
  obtain ⟨_,_,_,_,hOld⟩:=actual_context_periodic_phase_data C
  obtain ⟨z,hz⟩:=(B.Rgeo 0).2.2.2.nonempty.image C.H.symm
  have hzP:z∈P:=hPzero hz
  have hzE:z∈Ephys:=hBase hzP
  have hEconn:IsPreconnected Ephys:=by rw [hE];exact isPreconnected_connectedComponentIn
  have hEpre:Ephys⊆G⁻¹'C.K:=by rw[hE];exact (connectedComponentIn_subset _ _).trans (preimage_mono hPK)
  have hSub:Ephys⊆C.K:=by
    rw [hOld s z (hPK hzP)]
    exact hEconn.subset_connectedComponentIn hzE hEpre
  have hImage(t:ℕ)(ht:t≤s):R t⊆G⁻¹'P:=by
    intro z hz
    change G z∈P
    have h:=mem_image_of_mem G hz
    rw [B.physicalImage t s ht] at h
    exact hQsub _ h
  have hComp:Ephys=connectedComponentIn (G⁻¹'P) z:=
    hE.trans (connectedComponentIn_eq (hE ▸ hzE))
  have hRing:∀t≤s,R t⊆Ephys:=by
    intro t
    induction t with
    | zero=>intro ht;exact hPzero.trans hBase
    | succ t ih=>
      intro ht
      have hIt:=ih (Nat.le_of_succ_le ht)
      have hw:(B.V (t+1)).x∈B.R t∩B.R (t+1):=(B.Rtouch t).symm ▸ mem_singleton _
      let w:=C.H.symm (B.V (t+1)).x
      have hw0:w∈Ephys:=hIt (mem_image_of_mem _ hw.1)
      have hw1:w∈R (t+1):=mem_image_of_mem _ hw.2
      rw [hE,connectedComponentIn_eq (hE ▸ hw0)]
      exact ((B.physicalP (t+1)).2.1.isPreconnected).subset_connectedComponentIn hw1 (hImage (t+1) ht)
  exact ⟨hSub,hRing⟩

/-- Four actual selected fat obstacles at q−1,q+1,2q−1,2q+1.
Every terminal in the true deepest closed beta window lies in
all four physical test windows. This is an endpoint theorem,
not a claimed bound on the entire exterior physical sector. -/
theorem actual_original_fat_prefix_at_selected
    {d p q:ℕ}{hd:2≤d}{c:ℂ}{O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    (F:OriginalFatStagePacket (hd:=hd) O N)(k:Fin p)(s:ℕ)(hq:2≤q)(hs:3*q+10≤s)
    {Ephys:Set ℂ}{x:ℂ}
    (hE:Ephys=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'actualFlower N.L k) x)
    (hBase:actualFlower N.L k⊆Ephys)(hEn:Ephys.Nonempty)
    (hBc:IsCompact (actualFlower N.L k))(hBp:IsPreconnected (actualFlower N.L k)):
    let C:=F.C k
    let B:=F.fat k
    let M:=⋃j:Fin q,(criticalIter d F.a)^[j.val] ''littleFill F.L.L
    ∃Gf:FiniteFatPrefixGeometry hd c Ephys (C.H.symm ''M),
      C.H.symm ''M=actualFlower N.L k∧
      Gf.C=(fun t=>C.H.symm ''B.R t)∧Gf.t=(fun j:Fin 4=>
        if j=0 then q-1 else if j=1 then q+1 else if j=2 then 2*q-1 else 2*q+1)∧
      (∀j,Gf.V j=(B.W (Gf.t j+1)).S)∧
      ∀y∈Ephys,y∈closure (B.W (2*q+2)).S.reg→∀j,y∈closure (Gf.V j).reg:=by
  dsimp only
  let C:=F.C k
  let B:=F.fat k
  let P:=actualFlower N.L k
  let M:=⋃j:Fin q,(criticalIter d F.a)^[j.val] ''littleFill F.L.L
  let t:Fin 4→ℕ:=fun j=>if j=0 then q-1 else if j=1 then q+1 else if j=2 then 2*q-1 else 2*q+1
  have hCi:C.i=k:=(F.ctx k).2.2.2
  have hImg:C.H ''P=M:=by rw [show P=actualFlower N.L C.i by rw[hCi]];exact B.bushImage
  have hMe:C.H.symm ''M=P:=by rw [←hImg,image_image];simp
  have hM:IsCompact M:=hImg ▸ hBc.image C.H.continuous
  have hMp:IsPreconnected M:=hImg ▸ (hBp.image C.H C.H.continuous.continuousOn)
  have hMT:C.H.symm ''M⊆Ephys:=hMe.symm ▸ hBase
  have hR0:B.R 0⊆M:=by
    rw [B.Rzero]
    intro z hz
    exact mem_iUnion.2 ⟨⟨0,C.hq⟩,by simpa using hz⟩
  have hRG(r:ℕ):B.R r⊆filledJuliaSet d F.a:=fun z hz=>(B.Rwin r r le_rfl hz).2
  have hTpos:∀j,0<t j:=by intro j;fin_cases j <;> simp [t] <;> omega
  have hTle:∀j,t j+1≤2*q+2:=by intro j;fin_cases j <;> simp [t] <;> omega
  obtain ⟨hEK,hRsub⟩:=actual_original_fat_pieces_in_selected F k s hE hBase hEn
  have hRT:∀j,∀r≤t j,C.H.symm ''B.R r⊆Ephys:=by
    intro j r hr
    exact hRsub r (by have:=hTle j;omega)
  obtain ⟨Gf,hC,hW,ht,hV⟩:=actual_finite_fat_prefix_geometry_from_model C hM hMp hMT
    B.R B.V B.W hR0 B.Rgeo hRG B.Rtouch B.Rdisjoint B.Rbush (fun r=>by rw [inter_comm (filledJuliaSet d F.a)];exact B.Rcontact r) B.different
    (fun r=>(B.physicalAttached r).2) t hTpos hRT
  refine ⟨Gf,hMe,hC,ht,?_,?_⟩
  · intro j
    rw [ht]
    exact hV j
  · intro y hy hyW j
    rw [hV j]
    exact actual_physical_terminal_in_all_earlier_windows C B.V B.W B.Vnest (hEK hy) hyW _ (hTle j)

end GeneralMultibrot.ActualALMeasuredSelection
