/- The actual finite mark accesses start at different exterior
points (different phase heights). Put them at one common base
by calibrated exterior connectors only, then cancel those same
connectors after the residual group comparison. No modification
of the original true forward E family is made. -/
module
public import GeneralMultibrot.ActualB13FreeGroupResidualTransport
public import GeneralMultibrot.ActualB13ReferenceArmTransport
public import GeneralMultibrot.ActualB13LandedPrefixCmp
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1

theorem actual_prefix_landed_path {O:Set ℂ}{p s x:ℂ}{r g:ℝ→ℂ}
    (R:FullPath O p s r)(G:LandedPath O s x g):LandedPath O p x (join r g):=by
  refine ⟨join_continuous R.1 G.1 (R.2.2.2.trans G.2.2.1.symm),?_,
    (join_zero _ _).trans R.2.2.1,(join_one _ _).trans G.2.2.2⟩
  intro t ht
  rw[join]
  split_ifs with ht'
  · exact R.2.1 ⟨by linarith[ht.1],by linarith⟩
  · exact G.2.1 ⟨by linarith,by linarith[ht.2]⟩

theorem actual_cancel_shared_prefix {O:Set ℂ}{p s x:ℂ}{r g h:ℝ→ℂ}
    (R:FullPath O p s r)(G:LandedPath O s x g)(H:LandedPath O s x h)
    (C:Lnd O (join r g) (join r h)):Lnd O g h:=by
  have hC:=R.reverse.refl_class.cat C (by rw[join_zero,R.2.2.1];exact R.reverse.2.2.2)
  have hi : reversePath (reversePath r) = r := by funext t; simp [reversePath]
  have hcG := actual_reference_arm_cancel R.reverse G
  have hcH := actual_reference_arm_cancel R.reverse H
  rw [hi] at hcG hcH
  exact hcG.symm.trans (hC.trans hcH)

theorem actual_variable_start_family_upgrade {n:ℕ}
    (x y:Fin n→ℂ)(hX:Injective x)(hY:Injective y)
    {p p':ℂ}(hp:p∉range x)(hp':p'∉range y)
    (F J:BasedComplementMap (range x)ᶜ (range y)ᶜ ⟨p,hp⟩ ⟨p',hp'⟩)
    (hF:NoWanderingDomains.SensePreserving F.F)(hJ:NoWanderingDomains.SensePreserving J.F)
    (hFx:∀i,F.F (x i)=y i)(hJx:∀i,J.F (x i)=y i)
    (s s':Fin n→ℂ)(hFs:∀i,F.F (s i)=s' i)(hJs:∀i,J.F (s i)=s' i)
    (r r':Fin n→ℝ→ℂ)
    (hR:∀i,FullPath (range x)ᶜ p (s i) (r i))
    (hR':∀i,FullPath (range y)ᶜ p' (s' i) (r' i))
    (hFR:∀i,Lnd (range y)ᶜ (F.F∘r i) (r' i))
    (hJR:∀i,Lnd (range y)ᶜ (J.F∘r i) (r' i))
    (g e e':Fin n→ℝ→ℂ)(hG:∀i,LandedPath (range x)ᶜ (s i) (x i) (g i))
    (hE:∀i,LandedPath (range x)ᶜ (s i) (x i) (e i))
    (hRef:∀i,Lnd (range y)ᶜ (F.F∘g i) (J.F∘g i))
    (hTrue:∀i,Lnd (range y)ᶜ (F.F∘e i) (e' i)):
    ∀i,Lnd (range y)ᶜ (J.F∘e i) (e' i):=by
  let O:=(range y)ᶜ
  let G:=fun i=>join (r i) (g i)
  let E:=fun i=>join (r i) (e i)
  let E':=fun i=>join (r' i) (e' i)
  have hRef'(i:Fin n):Lnd O (F.F∘G i) (J.F∘G i):=by
    simp only [G,comp_join_eq]
    exact ((hFR i).trans (hJR i).symm).cat (hRef i)
      (congrArg F.F ((hR i).2.2.2.trans (hG i).2.2.1.symm))
  have hTrue'(i:Fin n):Lnd O (F.F∘E i) (E' i):=by
    simp only [E,E',comp_join_eq]
    exact (hFR i).cat (hTrue i)
      (congrArg F.F ((hR i).2.2.2.trans (hE i).2.2.1.symm))
  have h:=actual_finite_landed_family_upgrade_unconditional x y hX hY hp hp' F J hF hJ hFx hJx
    G E E' (fun i=>actual_prefix_landed_path (hR i) (hG i))
    (fun i=>actual_prefix_landed_path (hR i) (hE i)) hRef' hTrue'
  intro i
  have C:Lnd O (J.F∘e i) (J.F∘e i):=
    Lnd.refl (J.continuous.comp_continuousOn (hE i).1) (J.maps.comp (hE i).2.1)
  have H:= (hJR i).cat C
    (congrArg J.F ((hR i).2.2.2.trans (hE i).2.2.1.symm))
  have h' :Lnd O (join (J.F∘r i) (J.F∘e i)) (join (r' i) (e' i)):=by
    simpa only [E,E',comp_join_eq] using h i
  have A:LandedPath O (s' i) (y i) (J.F∘e i):=
    ⟨J.continuous.comp_continuousOn (hE i).1,J.maps.comp (hE i).2.1,
      by simp[Function.comp_apply,(hE i).2.2.1,hJs],
      by simp[Function.comp_apply,(hE i).2.2.2,hJx]⟩
  have B:LandedPath O (s' i) (y i) (e' i):=by
    have T:=(hTrue i).right_path
    simpa only[Function.comp_apply,(hE i).2.2.1,(hE i).2.2.2,hFs i,hFx i] using T
  exact actual_cancel_shared_prefix (hR' i) A B (H.symm.trans h')

end GeneralMultibrot.ActualNormalizedFilledEnd
