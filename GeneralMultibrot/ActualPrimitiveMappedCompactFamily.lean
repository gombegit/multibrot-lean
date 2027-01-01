/- Complete simultaneous actual marked raw-block compactification,
at the genuine physical primitive center collars. Same source raw
ranges, true end-index correspondence, proper homotopy and pairwise
disjoint compact outputs; no abstract class correspondence premise. -/
module
public import GeneralMultibrot.ActualPrimitiveMappedRawSeedRecovery
public import GeneralMultibrot.ActualPrimitiveFiniteCompactRepresentatives
@[expose] public section
noncomputable section
open Set Topology Metric Function
open GeneralMultibrot.ActualPrimitiveSemiClosedCollar
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery
open GeneralMultibrot.ActualPrimitiveMarkedCollapse
open GeneralMultibrot.ActualPrimitiveMappedRawSeedRecovery
open GeneralMultibrot.ActualPrimitiveCompactRepresentative
open GeneralMultibrot.ActualPrimitiveFiniteCompactRepresentatives
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (qL qR revJ)
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
namespace GeneralMultibrot.ActualPrimitiveMappedCompactFamily
set_option maxHeartbeats 3300000
local notation "I₀"=>unitInterval
local notation "J"=>GeneralMultibrot.ActualPrimitiveRadialTailRecovery.J
variable {ι κ:Type*}(E:κ→ℂ≃ₜℂ)
theorem actual_low_norm (i:κ)(β:J→centerExterior E)
    (h:∀O:Set ℂ,IsOpen O→disk E i⊆O→∃δ>0,∀t:J,(t:ℝ)<δ→(β t:ℂ)∈O):
    ∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E β i t‖<1+ε:=by
  intro ε hε
  let O:=E i ''ball (0:ℂ) (1+ε)
  have hO:IsOpen O:=(E i).isOpenMap _ isOpen_ball
  have hSub:disk E i⊆O:=image_mono (closedBall_subset_ball (by linarith))
  obtain ⟨δ,hδ,hD⟩:=h O hO hSub
  refine ⟨δ,hδ,fun t ht=>?_⟩
  obtain ⟨x,hx,he⟩:=hD t ht
  change ‖(E i).symm (β t:ℂ)‖<1+ε
  rw [←he,(E i).symm_apply_apply]
  simpa [mem_ball,dist_zero_right] using hx

theorem actual_high_norm (i:κ)(β:J→centerExterior E)
    (h:∀O:Set ℂ,IsOpen O→disk E i⊆O→∃δ>0,∀t:J,1-δ<(t:ℝ)→(β t:ℂ)∈O):
    ∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E β i t‖<1+ε:=by
  intro ε hε
  let O:=E i ''ball (0:ℂ) (1+ε)
  have hO:IsOpen O:=(E i).isOpenMap _ isOpen_ball
  have hSub:disk E i⊆O:=image_mono (closedBall_subset_ball (by linarith))
  obtain ⟨δ,hδ,hD⟩:=h O hO hSub
  refine ⟨δ,hδ,fun t ht=>?_⟩
  have hRt:1-δ<(revJ t:ℝ):=by change 1-δ<1-(t:ℝ);linarith
  obtain ⟨x,hx,he⟩:=hD (revJ t) hRt
  change ‖(E i).symm (β (revJ t):ℂ)‖<1+ε
  rw [←he,(E i).symm_apply_apply]
  simpa [mem_ball,dist_zero_right] using hx

def aCut:J:=⟨1/3,by norm_num,by norm_num⟩
def bCut:J:=⟨2/3,by norm_num,by norm_num⟩

variable (W G:ι→Set ℂ)(A:∀i,Collar (W i) (G i))
variable (r:κ→ℝ)(hR:∀i,1<r i)
variable (hD:Pairwise (Disjoint on fun i=>E i ''closedBall 0 (r i)))
variable (M:↥((coreUnion G)ᶜ)≃ₜ(centerExterior E))
variable (k:ℂ→ℂ)(hM:∀z:↥((coreUnion G)ᶜ),(M z:ℂ)=k z)
variable (idx:ι≃κ)
variable (hEnd:∀i,EndTo (G i) (disk E (idx i)) k)
variable (hBuf:∀i,∀z∈closure (W i)\G i,k z∈E (idx i) ''closedBall 0 (r (idx i)))
variable {σ:Type*}[Finite σ]
variable (g:σ→C(I₀,ℂ))(left right:σ→ι)
structure MappedFamily where
  seed:∀u,MappedSeed W G (i:=left u) (j:=right u) (g u) E r M k idx
  rep:∀u,Representative E r (seed u).path (idx (left u)) (idx (right u)) aCut bCut
  raw:∀u t,(rep u).compact (clos (middleAt t))=k (g u t)
  disjoint:Pairwise (Disjoint on fun u=>range (rep u).compact)
variable (hWo:∀i,IsOpen (W i))(hW:Pairwise (Disjoint on fun i=>closure (W i)))(hG:∀i,G i⊆W i)
variable (h0:∀u,g u 0∈frontier (W (left u)))(h1:∀u,g u 1∈frontier (W (right u)))
variable (hMid:∀u t,t≠0→t≠1→∀i,g u t∉closure (W i))
variable (hI:∀u,Injective (g u))(hSep:Pairwise (Disjoint on fun u=>range (g u)))
include A hR hD hM hEnd hBuf hWo hW hG h0 h1 hMid hI hSep in
theorem actual_mapped_compact_family:Nonempty (MappedFamily E W G r M k idx g left right):=by
  obtain ⟨S,hS⟩:=actual_mapped_finite_seeds W G A hWo hW hG E r M k hM idx hEnd hBuf
    g left right h0 h1 hMid hI hSep
  obtain ⟨P,hP⟩:=actual_finite_compact_representatives E r hR hD (fun u=>(S u).path)
    (idx∘left) (idx∘right) (fun _=>aCut) (fun _=>bCut) (fun _=>by norm_num [aCut,bCut])
    (fun u=>(S u).cont) (fun u=>(S u).injective) hS
    (fun u t ht=>(S u).start_buf t ht) (fun u t ht=>(S u).finish_buf t ht)
    (fun u=>actual_low_norm E (idx (left u)) (S u).path (S u).start_low)
    (fun u=>actual_high_norm E (idx (right u)) (S u).path (S u).finish_low)
  refine ⟨⟨S,P,?_,hP⟩⟩
  intro u t
  rw [(P u).exactRaw (middleAt t)]
  · exact (S u).middle_eq t
  · constructor
    · change (1/3:ℝ)≤(1+(t:ℝ))/3
      linarith [t.property.1]
    · change (1+(t:ℝ))/3≤(2/3:ℝ)
      linarith [t.property.2]
end GeneralMultibrot.ActualPrimitiveMappedCompactFamily
#print axioms GeneralMultibrot.ActualPrimitiveMappedCompactFamily.actual_mapped_compact_family
