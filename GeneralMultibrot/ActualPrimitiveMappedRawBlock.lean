/-
Reconstructed after executor reset. Literal actual source crossing,
true topological marked center map, and a genuine compact embedded
radialized center representative with open proper homotopy.
Only the two actual marked low tails are changed.
-/
module
public import GeneralMultibrot.ActualPrimitiveMappedCompactFamily
public import GeneralMultibrot.ActualPrimitiveCompactRepresentative
public import GeneralMultibrot.PrimitiveKahnSourcePaths
public import GeneralMultibrot.RouteArcCountB
@[expose] public section
noncomputable section
open Set Topology Metric Function
open GeneralMultibrot.ActualPrimitiveSemiClosedCollar
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery
open GeneralMultibrot.ActualPrimitiveMarkedCollapse
open GeneralMultibrot.ActualPrimitiveMappedRawSeedRecovery (MappedSeed actual_mapped_raw_seed)
open GeneralMultibrot.ActualPrimitiveMappedCompactFamily
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceInjective
open GeneralMultibrot.ActualPrimitiveCompactRepresentative
open GeneralMultibrot.ActualPrimitiveCutSelectionRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (qL qR revJ mem_broad_iff)
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualPrimitiveMappedRawBlock
set_option Elab.async false
set_option maxHeartbeats 3500000
local notation "I₀"=>unitInterval
local notation "J"=>GeneralMultibrot.ActualPrimitiveRadialTailRecovery.J
abbrev disk {κ:Type*}(E:κ→ℂ≃ₜℂ)(i:κ):Set ℂ:=
  GeneralMultibrot.ActualPrimitiveMappedRawSeedRecovery.disk E i
abbrev centerExterior {κ:Type*}(E:κ→ℂ≃ₜℂ):Set ℂ:=
  GeneralMultibrot.ActualPrimitiveMappedRawSeedRecovery.centerExterior E

variable {ι κ:Type*} {i j:ι}
structure Block (W G:ι→Set ℂ) (A:∀i,Collar (W i) (G i))
    (hWo:∀i,IsOpen (W i)) (hD:Pairwise (Disjoint on fun i=>closure (W i)))
    (hG:∀i,G i⊆W i) {V:Set ℂ}(hWU:∀i,closure (W i)⊆V)
    (γ:C(I₀,ℂ)) (h0:γ 0∈frontier (W i)) (h1:γ 1∈frontier (W j))
    (hRange:range γ⊆V) (hMid:∀u:I₀,u≠0→u≠1→∀k,γ u∉closure (W k))
    (E:κ→ℂ≃ₜℂ) (r:κ→ℝ)
    (M:↥((coreUnion G)ᶜ)≃ₜ(centerExterior E)) (k:ℂ→ℂ)(idx:ι≃κ) where
  seed:MappedSeed W G (i:=i) (j:=j) γ E r M k idx
  compact:C(I₀,ℂ)
  proper:Proper (⋃u,disk E u) compact
  injective:Injective compact
  start:compact 0∈disk E (idx i)
  finish:compact 1∈disk E (idx j)
  raw_eq:∀u:I₀,compact (clos (middleAt u))=k (γ u)
  left_stub:∀u:I₀,(u:ℝ)≤1/3→compact u∈E (idx i) ''closedBall 0 (r (idx i))
  right_stub:∀u:I₀,2/3≤(u:ℝ)→compact u∈E (idx j) ''closedBall 0 (r (idx j))
  open_class:PHom seed.path (fun t=>⟨compact (clos t),proper.2.2 _ (fun h=>t.property.1.ne'
    (congrArg Subtype.val h)) (fun h=>t.property.2.ne (congrArg Subtype.val h))⟩)

open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery in
/-- Uniform approach in the real physical center chart is obtained
from the actual neighborhood end witness, not an assumed landing. -/
theorem actual_norm_end_of_approach (E:κ→ℂ≃ₜℂ)(k:κ)(β:J→centerExterior E)
    (h:∀O:Set ℂ,IsOpen O→disk E k⊆O→∃δ>0,∀t:J,(t:ℝ)<δ→(β t:ℂ)∈O):
    ∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖(E k).symm (β t:ℂ)‖<1+ε:=by
  intro ε hε
  let O:=E k ''ball (0:ℂ) (1+ε)
  have hO:IsOpen O:=(E k).isOpenMap _ isOpen_ball
  have hSub:disk E k⊆O:=image_mono (closedBall_subset_ball (by linarith))
  obtain ⟨δ,hδ,hD⟩:=h O hO hSub
  refine ⟨δ,hδ,fun t ht=>?_⟩
  obtain ⟨x,hx,he⟩:=hD t ht
  rw [←he,(E k).symm_apply_apply]
  simpa [mem_ball,dist_zero_right] using hx

variable {V:Set ℂ}
variable (W G:ι→Set ℂ) (A:∀i,Collar (W i) (G i))
variable (hWo:∀i,IsOpen (W i)) (hDis:Pairwise (Disjoint on fun i=>closure (W i)))
variable (hGU:∀i,G i⊆W i) (hWU:∀i,closure (W i)⊆V)
variable (γ:C(I₀,ℂ)) (h0:γ 0∈frontier (W i)) (h1:γ 1∈frontier (W j))
variable (hRange:range γ⊆V) (hMid:∀u:I₀,u≠0→u≠1→∀k,γ u∉closure (W k))
variable (hI:Injective γ)
variable (E:κ→ℂ≃ₜℂ) (r:κ→ℝ) (hR:∀u,1<r u)
variable (hD:Pairwise (Disjoint on fun u=>E u ''closedBall 0 (r u)))
variable (M:↥((coreUnion G)ᶜ)≃ₜ(centerExterior E)) (k:ℂ→ℂ)
variable (hM:∀z:↥((coreUnion G)ᶜ),(M z:ℂ)=k z) (idx:ι≃κ)
variable (hEnd:∀i,EndTo (G i) (disk E (idx i)) k)
variable (hBuf:∀u,∀z∈closure (W u)\G u,k z∈E (idx u) ''closedBall 0 (r (idx u)))

include hI hR hD hM hEnd hBuf in
theorem actual_mapped_raw_block:
    Nonempty (Block W G A hWo hDis hGU hWU γ h0 h1 hRange hMid E r M k idx):=by
  obtain ⟨S⟩:=actual_mapped_raw_seed (W:=W) (G:=G) (A:=A) (γ:=γ)
    (hWo:=hWo) (hD:=hDis) (hG:=hGU) (h0:=h0) (h1:=h1) (hMid:=hMid) (hInj:=hI)
    (E:=E) (r:=r) (M:=M) (k:=k) (hM:=hM) (idx:=idx) (hEnd:=hEnd) (hBuf:=hBuf)
  let β:=S.path
  let a:J:=⟨1/3,by norm_num,by norm_num⟩
  let b:J:=⟨2/3,by norm_num,by norm_num⟩
  have hab:(a:ℝ)≤b:=by norm_num [a,b]
  have hLow:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E β (idx i) t‖<1+ε:=
    actual_norm_end_of_approach E (idx i) β S.start_low
  have hHigh:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E β (idx j) t‖<1+ε:=by
    intro ε he
    let O:=E (idx j) ''ball (0:ℂ) (1+ε)
    have hO:IsOpen O:=(E (idx j)).isOpenMap _ isOpen_ball
    have hSub:disk E (idx j)⊆O:=image_mono (closedBall_subset_ball (by linarith))
    obtain ⟨δ,hδ,hD⟩:=S.finish_low O hO hSub
    refine ⟨δ,hδ,fun t ht=>?_⟩
    have hRev:1-δ<(revJ t:ℝ):=by change 1-δ<1-(t:ℝ);linarith
    obtain ⟨x,hx,heq⟩:=hD (revJ t) hRev
    unfold qR
    rw [←heq,(E (idx j)).symm_apply_apply]
    simpa [mem_ball,dist_zero_right] using hx
  obtain ⟨Q⟩:=actual_compact_representative E r β (idx i) (idx j) a b hab
    hR hD S.cont S.injective S.start_buf S.finish_buf hLow hHigh
  have hP:Proper (⋃u,disk E u) Q.compact:=
    ⟨mem_iUnion.2 ⟨idx i,Q.start⟩,mem_iUnion.2 ⟨idx j,Q.finish⟩,
      fun t ht0 ht1=>Q.interior t ht0 ht1⟩
  refine ⟨⟨S,Q.compact,hP,Q.injective,Q.start,Q.finish,?_,
    Q.startBroad,Q.finishBroad,⟨Q.H,Q.proper,Q.startHom,fun t=>Subtype.ext (Q.finishHom t)⟩⟩⟩
  intro t
  rw [Q.exactRaw]
  · exact S.middle_eq t
  · constructor
    · change (1/3:ℝ)≤(1+(t:ℝ))/3
      linarith [t.property.1]
    · change (1+(t:ℝ))/3≤2/3
      linarith [t.property.2]
section
variable {σ:Type*}[Finite σ]
variable (g:σ→C(I₀,ℂ))(lf rf:σ→ι)
variable (h₀:∀u,g u 0∈frontier (W (lf u)))(h₁:∀u,g u 1∈frontier (W (rf u)))
variable (hV:∀u,range (g u)⊆V)
variable (hMiddle:∀u t,t≠0→t≠1→∀i,g u t∉closure (W i))
variable (hInj:∀u,Injective (g u))(hSep:Pairwise (Disjoint on fun u=>range (g u)))
include hR hD hM hEnd hBuf hInj hSep in
/-- Thin literal Kahn Block adapter to the audited actual simultaneous
marked compact family. The two old physical collar labels and all raw
ranges are the very same in the resulting proper block record. -/
theorem actual_mapped_raw_blocks:
    ∃Q:∀u,Block W G A hWo hDis hGU hWU (g u) (h₀ u) (h₁ u) (hV u) (hMiddle u) E r M k idx,
      Pairwise (Disjoint on fun u=>range (Q u).compact):=by
  obtain ⟨S⟩:=actual_mapped_compact_family E W G A r hR hD M k hM idx hEnd hBuf
    g lf rf hWo hDis hGU h₀ h₁ hMiddle hInj hSep
  let Q(u:σ):Block W G A hWo hDis hGU hWU (g u) (h₀ u) (h₁ u) (hV u) (hMiddle u) E r M k idx:=by
    let P:=S.rep u
    have hP:Proper (⋃j,disk E j) P.compact:=
      ⟨mem_iUnion.2 ⟨idx (lf u),P.start⟩,mem_iUnion.2 ⟨idx (rf u),P.finish⟩,
        fun t ht0 ht1=>P.interior t ht0 ht1⟩
    exact ⟨S.seed u,P.compact,hP,P.injective,P.start,P.finish,S.raw u,
      P.startBroad,P.finishBroad,⟨P.H,P.proper,P.startHom,fun t=>Subtype.ext (P.finishHom t)⟩⟩
  exact ⟨Q,S.disjoint⟩
end
end GeneralMultibrot.ActualPrimitiveMappedRawBlock
#print axioms GeneralMultibrot.ActualPrimitiveMappedRawBlock.actual_mapped_raw_block

#print axioms GeneralMultibrot.ActualPrimitiveMappedRawBlock.actual_mapped_raw_blocks
