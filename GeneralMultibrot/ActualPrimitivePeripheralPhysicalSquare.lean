/- Compress the whole true ordinary marked homotopy of an actual
peripheral source loop. The resulting terminal loop is essential in
the *old* canonical complement. Actual endpoint track retained
pointwise; this is the square consumed by the peripheral normalizer. -/
module
public import GeneralMultibrot.ActualPrimitivePeripheralCompressedSystem
public import GeneralMultibrot.ActualPrimitivePeripheralEssentialTerminal
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.AnnularMarking (WindingWitness)
open GeneralMultibrot.ActualPrimitivePeripheralLoopLift
open GeneralMultibrot.ActualPrimitivePeripheralCompressedSystem
open GeneralMultibrot.ActualPrimitiveSmallPeripheralLoop
open GeneralMultibrot.ActualPrimitivePeripheralEssentialTerminal
namespace GeneralMultibrot.ActualPrimitivePeripheralPhysicalSquare
set_option maxHeartbeats 2300000
local notation "I₀"=>unitInterval
local notation "B"=>ball (0:ℂ) 1

variable {n:ℕ}(D:Fin n→Set ℂ)
variable {X₀ X₁:Set ℂ} (hX:X₁⊆X₀)
variable {A:ℝ × ℂ→ℂ}(hAc:ContinuousOn A (Icc 0 1 ×ˢX₁))
variable (hA:MapsTo A (Icc 0 1 ×ˢX₁) ((⋃i,D i)ᶜ))
variable {f₀ g₀:ℂ→ℂ}(hf₀:∀z∈X₁,A (0,z)=f₀ z)
variable (hg₀:ContinuousOn g₀ ((⋃i,D i)ᶜ))(hgMap:MapsTo g₀ ((⋃i,D i)ᶜ) X₀)
variable (hgInv:∀z∈X₀,g₀ (f₀ z)=z)

variable (l:C(I₀,ℂ))(hl:∀t,l t∈X₁)(hClosed:l 1=l 0)
variable {q:ℂ}(hq:q∉X₀){L:ℝ→ℂ}(hW:WindingWitness (extI l) q 1 L)

include hX hAc hA hf₀ hg₀ hgMap hgInv hl hClosed hq hW in
theorem actual_essential_compressed_square:
    ∃G:C(I₀×I₀,ℂ),
      (∀s t:I₀,G (s,t)=C (A ((s:ℝ),l t)))∧
      (∀u,G u∈(physicalDomain B (fun i=>C ''D i)))∧(∀s:I₀,G (s,1)=G (s,0))∧¬ConstLoop (physicalDomain B (fun i=>C ''D i)) (G.curry 1):=by
  let m:I₀×I₀→ℝ × ℂ:=fun z=>((z.1:ℝ),l z.2)
  have hm:Continuous m:=continuous_subtype_val.comp continuous_fst |>.prodMk
    (l.continuous.comp continuous_snd)
  have hM:∀z,m z∈Icc 0 1×ˢX₁:=fun z=>⟨z.1.property,hl z.2⟩
  let G:C(I₀×I₀,ℂ):=⟨C ∘ A ∘ m,C_cont.comp (hAc.comp_continuous hm hM)⟩
  have hG(u:I₀×I₀):G u∈(physicalDomain B (fun i=>C ''D i)):=(actual_compressed_exterior D _).mp (hA (hM u))
  have hLoop(s:I₀):G (s,1)=G (s,0):=by
    change C (A ((s:ℝ),l 1))=C (A ((s:ℝ),l 0));rw [hClosed]
  let F:ℂ→ℂ:=g₀ ∘ E
  have hYB:(physicalDomain B (fun i=>C ''D i))⊆B:=sdiff_subset
  have hF:ContinuousOn F (physicalDomain B (fun i=>C ''D i)):=hg₀.comp (E_cont.mono hYB) (fun z hz=>actual_expand_exterior D hz)
  have hFmap:MapsTo F (physicalDomain B (fun i=>C ''D i)) X₀:=fun z hz=>hgMap (actual_expand_exterior D hz)
  have hFi(t:I₀):l t=F ((G.curry 0) t):=by
    change l t=g₀ (E (C (A (0,l t))))
    rw [E_C,hf₀ _ (hl t),hgInv _ (hX (hl t))]
  refine ⟨G,fun _ _=>rfl,hG,hLoop,?_⟩
  exact actual_essential_terminal (a:=G.curry 0) (l:=l)
    ⟨G,hG,fun _=>rfl,fun _=>rfl,hLoop⟩ hF hFmap hFi hq hW

end GeneralMultibrot.ActualPrimitivePeripheralPhysicalSquare
#print axioms GeneralMultibrot.ActualPrimitivePeripheralPhysicalSquare.actual_essential_compressed_square
