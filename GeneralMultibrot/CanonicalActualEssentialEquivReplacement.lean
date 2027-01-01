/-
Private general-degree Multibrot. Put the actual chosen wide
representative of the genuine equivalent target marked side
class into the original source essential gap. Both endpoint
intervals are transported by actual inverse peripheral real
maps, with the exact two-end commuting covering square.
The physical image avoids the lift of the chosen vertical access
if the chosen genuine target representative avoided it, directly
by the true physical covering equation.
-/
module
public import GeneralMultibrot.CanonicalActualSideEquivPin
public import GeneralMultibrot.CanonicalActualEssentialInverseGap

@[expose] public section
open Set Filter Topology Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal

/-- Change only equal height index; the exact parametrized
physical ideal path is unchanged, not reselected. -/
def castProperHeight {u v:ℝ} (e:u=v) {J K:Set ℝ}
    (α:ProperIdealPath v 0 v J K) : ProperIdealPath u 0 u J K where
  path:=α.path
  interior:=fun t ht=>e.symm ▸ α.interior t ht
  start:=α.start
  finish:=⟨α.finish.1,α.finish.2.trans e.symm⟩

/-- Full nontrivial essential-gap inverse replacement for the
actual equivalent chosen target class, with correct near/far
source marks and exact physical avoidance of the preimage of
the target forbidden arc. All original and replacement
parametrizations are retained. -/
theorem actual_essential_equiv_inverse_replacement
    {ι κ : Type*} {Y Y' : Set ℂ} {N : ι→Filter ℂ} {N' : κ→Filter ℂ}
    {P : ι→ℂ→ℂ} {Q : κ→ℂ→ℂ} {h : ι→ℝ} {k : κ→ℝ}
    (HS : Sys Y N P h) (HT : Sys Y' N' Q k)
    (a : Arc P h) {m:ℕ} (l u:κ→Fin m→ℝ) (b b' : SideDatum Q k m) (heq:b.Equiv b')
    {F T V U R : ℂ→ℂ}
    (Rd : DifferentiableOn ℂ R (S (k b.arc.e))) (Rm : MapsTo R (S (k b.arc.e)) (S (h a.e)))
    (Tm : MapsTo T (S (h a.e)) (S (k b.arc.e))) (TR : ∀ z∈S (k b.arc.e),T (R z)=z)
    (Um : MapsTo U (S (h a.f)) (S (k b.arc.f))) (Vm : MapsTo V (S (k b.arc.f)) (S (h a.f)))
    (VU : ∀ z∈S (h a.f),V (U z)=z)
    (hSquare : ∀ z∈S (h a.e),b.arc.T (T z)=U (a.T z))
    (hPhysical : ∀ z∈S (h a.e),Q b.arc.e (T z)=F (P a.e z))
    {μ ν:ℝ→ℝ} (hμ:StrictMono μ) (hν:StrictMono ν)
    (Rlo:∀ x:ℝ,Tendsto R (𝓝[S (k b.arc.e)] (x:ℂ)) (𝓝 (μ x:ℂ)))
    (Vlo:∀ x:ℝ,Tendsto V (𝓝[S (k b.arc.f)] (x:ℂ)) (𝓝 (ν x:ℂ)))
    {J K:Set ℝ} (α:ProperIdealPath (k b'.arc.e) 0 (k b'.arc.e) J K)
    (hx:(α.path 0).re∈Ioo (l b'.arc.e b'.left+b'.lx) (u b'.arc.e b'.left+b'.lx))
    (y:ℝ) (hy:y∈Ioo (l b'.arc.f b'.right+b'.rx) (u b'.arc.f b'.right+b'.rx))
    (hLim:Tendsto (b'.arc.T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ))
      (𝓝[S (k b'.arc.f)] (y:ℂ)))
    {Bad:Set ℂ} (hAvoid:∀ t∈Ioo (0:I) 1,Q b'.arc.e (α.path t)∉Bad) :
    ∃ β:ProperIdealPath (h a.e) 0 (h a.e) univ univ,
      (β.path 0).re∈Ioo (μ (l b.arc.e b.left+b.lx)) (μ (u b.arc.e b.left+b.lx))∧
      (∃ y':ℝ,y'∈Ioo (ν (l b.arc.f b.right+b.rx)) (ν (u b.arc.f b.right+b.rx))∧
        (β.path 1).re∈a.J∧Tendsto (a.T∘(actualProperPath β).extend) (𝓝[<] 1)
          (𝓝[S (h a.f)] (y':ℂ)))∧
      (∀ t∈Ioo (0:I) 1,F (P a.e (β.path t))=Q b'.arc.e (α.path t))∧
      (∀ t∈Ioo (0:I) 1,P a.e (β.path t)∉F⁻¹' Bad) := by
  obtain ⟨n,p,ee,ef,hx',hy',hLim'⟩:=actual_side_equiv_real_pin l u b b' heq α hx y hy hLim
  let α' := castProperHeight (congrArg k ee) α
  have hα : ∀ t:I,α'.path t=α.path t := fun _=>rfl
  have hExt : (actualProperPath α').extend=(actualProperPath α).extend := rfl
  let x := (α.path 0).re+(n:ℝ)
  let y' := y+(p:ℝ)
  have hX:α'.path 0+n=(x:ℂ) := by
    rw [hα]
    apply Complex.ext <;> simp [x,α.start.2]
  have hY:Tendsto (fun t:ℝ=>b.arc.T ((actualProperPath α').extend t+n))
      (𝓝[<] 1) (𝓝[S (k b.arc.f)] (y':ℂ)) := by
    rw [hExt]
    simpa [y'] using hLim'
  obtain ⟨β,hβ0,hβ,hβ1,hβe⟩:=actual_nontrivial_essential_inverse_gap HS HT a b.arc
    Rd Rm Tm TR Um Vm VU hSquare α' n hX hY (Rlo x) (Vlo y')
  have hβPhys (t:I) (ht:t∈Ioo (0:I) 1) :
      F (P a.e (β.path t))=Q b'.arc.e (α.path t) := by
    rw [←hPhysical _ (β.interior t ht),hβ t ht,TR _ (add_mem (α'.interior t ht) n)]
    exact (HT.af b.arc.e).per (α'.interior t ht) n |>.trans (by rw [hα,ee])
  refine ⟨β,?_,⟨ν y',⟨hν hy'.1,hν hy'.2⟩,hβ1,hβe⟩,hβPhys,fun t ht he=>?_⟩
  · rw [hβ0]
    simpa [x] using (show μ x∈Ioo (μ (l b.arc.e b.left+b.lx)) (μ (u b.arc.e b.left+b.lx)) from
      ⟨hμ hx'.1,hμ hx'.2⟩)
  · exact hAvoid t ht ((hβPhys t ht) ▸ he)

end GeneralMultibrot.CanonicalFullContinuum
