/- Complete finite marked physical quotient sewing and actual global
multiplier-equivariant extension. The literal outer/inner contour
and log relations are the two boundary calibration anchors. All
local phase germs and their log lifts persist on the open physical
fundamental shell, and the full literal analytic contour collars
including the outer and inner seam remain intact. This theorem is geometric/analytic; actual
coherent sector labels and placing their compact trace in the
corresponding physical band remain explicit inputs. -/
module
public import GeneralMultibrot.ActualAKLSEquivariantContactCollars

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualAKLSHomotheticLogLift
open GeneralMultibrot.ActualAKLSLiftedQuotientPhaseSew
open GeneralMultibrot.ActualAKLSDeckOverwrite
open GeneralMultibrot.ActualAKLSEquivariantShellLog
open GeneralMultibrot.ActualAKLSEquivariantContactCollars
namespace GeneralMultibrot.ActualAKLSFiniteEquivariantQuotientSewCollars
set_option maxHeartbeats 6500000

theorem actual_finite_lifted_quotient_equivariant_sew_collars (m:ℕ)(hm:0<m)
    {a b u v:ℂ}(ha:‖a‖<1)(hb:‖b‖<1)(hu:exp u=a)(hv:exp v=b)
    (A B:ℕ→ℂ→ℂ)(βA βB:ℕ→NoWanderingDomains.BeltramiCoeff)
    (hA:∀j≤m,NoWanderingDomains.IsQCAnalytic (A j) (βA j))
    (hB:∀j≤m,NoWanderingDomains.IsQCAnalytic (B j) (βB j))
    (hNA:∀i j,i<j→j≤m→A j '' closedBall (0:ℂ) 1⊆diskImage (A i))
    (hNB:∀i j,i<j→j≤m→B j '' closedBall (0:ℂ) 1⊆diskImage (B i))
    (hA0:0∈diskImage (A m))(hB0:0∈diskImage (B m))
    (hAScale:∀z,A m z=a*A 0 z)(hBScale:∀z,B m z=b*B 0 z)
    (JA JB:ℕ→ℝ→ℂ)
    (hJAc:∀j≤m,Continuous (JA j))(hJBc:∀j≤m,Continuous (JB j))
    (hJAE:∀j≤m,∀t:ℝ,exp (JA j t)=A j (exp (angularDeck*(t:ℂ))))
    (hJBE:∀j≤m,∀t:ℝ,exp (JB j t)=B j (exp (angularDeck*(t:ℂ))))
    (hJAScale:∀t,JA m t=JA 0 t+u)(hJBScale:∀t,JB m t=JB 0 t+v)
    (K:Fin m→Set ℂ)(hK:∀i,IsCompact (K i))
    (L:Fin m→ℂ→ℂ)(βL:Fin m→NoWanderingDomains.BeltramiCoeff)
    (hL:∀i,NoWanderingDomains.IsQCAnalytic (L i) (βL i))
    (hL0:∀i,L i 0=0)
    (LL:Fin m→ℂ→ℂ)(hLLc:∀i,Continuous (LL i))
    (hLLE:∀i z,exp (LL i z)=L i (exp z))
    (hKA:∀i,K i⊆diskImage (A i.val)\(A (i.val+1) '' closedBall (0:ℂ) 1))
    (hKB:∀i,L i '' K i⊆diskImage (B i.val)\(B (i.val+1) '' closedBall (0:ℂ) 1)):
    ∃G:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic G bG∧G 0=0∧(∀w,G (a*w)=b*G w)∧
      (∀j≤m,∃V:Set ℂ,IsOpen V∧sphere (0:ℂ) 1⊆V∧∀z∈V,G (A j z)=B j z)∧
      ∃N:ℂ≃ₜℂ,∃bN:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic (N:ℂ→ℂ) bN∧bN.K≤bG.K∧
        (∀z,exp (N z)=G (exp z))∧
        (∀z,N (z+angularDeck)=N z+angularDeck)∧
        (∀z,N (z+u)=N z+v)∧(∀j≤m,∀t:ℝ,N (JA j t)=JB j t)∧
        ∀i,∃O:Set ℂ,IsOpen O∧K i⊆O∧O⊆diskImage (A 0)\closure (innerDisk a (diskImage (A 0)))∧
          EqOn G (L i) O∧∀z:ℂ,exp z∈O→N z=LL i z:=by
  obtain ⟨H,bH,hH,hH0,hImg,hCollar,M,hME,hMD,hML,hPatch⟩:=
    actual_finite_lifted_quotient_phase_sew m A B βA βB hA hB hNA hNB hA0 hB0
      JA JB hJAc hJBc hJAE hJBE K hK L βL hL hL0 LL hLLc hLLE hKA hKB
  have ha0:a≠0:=hu ▸ exp_ne_zero u
  have hb0:b≠0:=hv ▸ exp_ne_zero v
  let D:=diskImage (A 0)
  let E:=diskImage (B 0)
  have hAqc0:=hA 0 (Nat.zero_le m)
  have hBqc0:=hB 0 (Nat.zero_le m)
  have hDo:IsOpen D:=hAqc0.1.1.isOpenMap _ isOpen_ball
  have hEo:IsOpen E:=hBqc0.1.1.isOpenMap _ isOpen_ball
  have hDb:Bornology.IsBounded D:=((isCompact_closedBall (0:ℂ) 1).image hAqc0.1.1.continuous).isBounded.subset
    (image_mono ball_subset_closedBall)
  have hD0:0∈D:=hNA 0 m hm le_rfl (image_mono ball_subset_closedBall hA0)
  have hE0:0∈E:=hNB 0 m hm le_rfl (image_mono ball_subset_closedBall hB0)
  have hDcl:closure D=A 0 '' closedBall (0:ℂ) 1:=actual_diskImage_closure hAqc0
  have hEcl:closure E=B 0 '' closedBall (0:ℂ) 1:=actual_diskImage_closure hBqc0
  have hAdisk:diskImage (A m)=innerDisk a D:=by
    rw [show A m=(fun z:ℂ=>a*z) ∘ A 0 from funext hAScale]
    change ((fun z:ℂ=>a*z) ∘ A 0) '' ball (0:ℂ) 1=(fun z:ℂ=>a*z) '' (A 0 '' ball (0:ℂ) 1)
    rw [image_comp]
  have hBdisk:diskImage (B m)=innerDisk b E:=by
    rw [show B m=(fun z:ℂ=>b*z) ∘ B 0 from funext hBScale]
    change ((fun z:ℂ=>b*z) ∘ B 0) '' ball (0:ℂ) 1=(fun z:ℂ=>b*z) '' (B 0 '' ball (0:ℂ) 1)
    rw [image_comp]
  have hAcl:A m '' closedBall (0:ℂ) 1=innerDisk a (closure D):=by
    rw [show A m=(fun z:ℂ=>a*z) ∘ A 0 from funext hAScale,hDcl]
    change ((fun z:ℂ=>a*z) ∘ A 0) '' closedBall (0:ℂ) 1=(fun z:ℂ=>a*z) '' (A 0 '' closedBall (0:ℂ) 1)
    rw [image_comp]
  have hBcl:B m '' closedBall (0:ℂ) 1=innerDisk b (closure E):=by
    rw [show B m=(fun z:ℂ=>b*z) ∘ B 0 from funext hBScale,hEcl]
    change ((fun z:ℂ=>b*z) ∘ B 0) '' closedBall (0:ℂ) 1=(fun z:ℂ=>b*z) '' (B 0 '' closedBall (0:ℂ) 1)
    rw [image_comp]
  have hDnest:innerDisk a (closure D)⊆D:=hAcl ▸ hNA 0 m hm le_rfl
  have hEnest:innerDisk b (closure E)⊆E:=hBcl ▸ hNB 0 m hm le_rfl
  have hHimg:H '' D=E:=hImg 0 (Nat.zero_le m)
  have hHinner:H '' innerDisk a D=innerDisk b E:=by rw [←hAdisk,hImg m le_rfl,hBdisk]
  have hDFront:frontier D=A 0 '' sphere (0:ℂ) 1:=by
    let FA:=hAqc0.1.1.homeomorph (A 0)
    change frontier (FA '' ball (0:ℂ) 1)=FA '' sphere (0:ℂ) 1
    rw [←FA.image_frontier,frontier_ball _ one_ne_zero]
  obtain ⟨U,hU,hUS,hUeq⟩:=hCollar 0 (Nat.zero_le m)
  obtain ⟨V,hV,hVS,hVeq⟩:=hCollar m le_rfl
  let W:=A 0 '' (U∩V)
  have hW:IsOpen W:=hAqc0.1.1.isOpenMap _ (hU.inter hV)
  have hFront:frontier D⊆W:=by
    rw [hDFront]
    exact image_mono (fun z hz=>⟨hUS hz,hVS hz⟩)
  have hEq:∀z∈W,H (a*z)=b*H z:=by
    rintro _ ⟨z,hz,rfl⟩
    rw [←hAScale z,hVeq z hz.2,hBScale z,hUeq z hz.1]
  obtain ⟨G,bG,hG,hG0,hGeq,hGH⟩:=actual_deck_equivariant_extension (norm_pos_iff.2 ha0) ha
    (norm_pos_iff.2 hb0) hb hDo hEo hDb hD0 hE0 hDnest hEnest hH hH0 hHimg hHinner hW hFront hEq
  have hGCollar:=actual_equivariant_shell_retains_contour_collars hm ha0 hb0 A B βA hA hNA hAScale hBScale hGeq hGH hCollar
  have hMark:exp (JA 0 0)∈frontier D:=by
    rw [hDFront,hJAE _ (Nat.zero_le m)]
    apply mem_image_of_mem
    simp [mem_sphere_zero_iff_norm]
  have hMarkL:M (JA 0 0+u)=M (JA 0 0)+v:=by
    rw [←hJAScale 0,hML m le_rfl,hJBScale 0,hML 0 (Nat.zero_le m)]
  obtain ⟨N,hNE,hND,hNT,hNM⟩:=actual_equivariant_log_extension_of_shell_match
    ha0 hu hv hAqc0 hD0 hDnest hG hG0 hGeq M.continuous hME hGH hMark hMarkL
  obtain ⟨bN,hN,hNK⟩:=actual_exp_QC_lift hG N.isHomeomorph hNE
  let S:=D\closure (innerDisk a D)
  have hSo:IsOpen S:=hDo.sdiff isClosed_closure
  have hS:S⊆closure D\innerDisk a D:=fun z hz=>⟨subset_closure hz.1,fun h=>hz.2 (subset_closure h)⟩
  have hInnerCl:closure (innerDisk a D)=A m '' closedBall (0:ℂ) 1:=
    (innerDisk_closure ha0 D).trans hAcl.symm
  have hTrack(i:Fin m):K i⊆S:=by
    intro z hz
    have h:=hKA i hz
    refine ⟨?_,?_⟩
    · by_cases hi:i.val=0
      · simpa [D,hi] using h.1
      · exact hNA 0 i.val (Nat.pos_of_ne_zero hi) i.isLt.le (image_mono ball_subset_closedBall h.1)
    · intro he
      rw [hInnerCl] at he
      by_cases hi:i.val+1=m
      · exact h.2 (hi.symm ▸ he)
      · have hh:=hNA (i.val+1) m (by omega) le_rfl he
        exact h.2 (image_mono ball_subset_closedBall hh)
  have hCircle(j:ℕ)(hj:j≤m)(t:ℝ):exp (JA j t)∈closure D\innerDisk a D:=by
    let ζ:=exp (angularDeck*(t:ℂ))
    have hζn:‖ζ‖=1:=by dsimp [ζ];rw [norm_exp];unfold angularDeck;simp [mul_re,mul_im]
    have hζ:ζ∈sphere (0:ℂ) 1:=mem_sphere_zero_iff_norm.2 hζn
    have hζcl:ζ∈closedBall (0:ℂ) 1:=sphere_subset_closedBall hζ
    have hNo:A j ζ∉diskImage (A j):=by
      rintro ⟨w,hw,he⟩
      have he':w=ζ:=(hA j hj).1.1.injective he
      have hn:‖ζ‖<1:=mem_ball_zero_iff.1 (he' ▸ hw)
      exact (not_lt_of_ge hζn.ge) hn
    rw [hJAE j hj]
    change A j ζ∈closure D\innerDisk a D
    refine ⟨?_,?_⟩
    · by_cases h:j=0
      · rw [h,hDcl];exact mem_image_of_mem _ hζcl
      · exact subset_closure (hNA 0 j (Nat.pos_of_ne_zero h) hj (mem_image_of_mem _ hζcl))
    · intro h
      rw [←hAdisk] at h
      by_cases hL:j=m
      · exact hNo (hL.symm ▸ h)
      · exact hNo (hNA j m (lt_of_le_of_ne hj hL) le_rfl (image_mono ball_subset_closedBall h))
  refine ⟨G,bG,hG,hG0,hGeq,hGCollar,N,bN,hN,hNK,hNE,hND,hNT,?_,?_⟩
  · intro j hj t
    exact (hNM (hCircle j hj t)).trans (hML j hj t)
  · intro i
    obtain ⟨O,hO,hKO,hHL,hMLL⟩:=hPatch i
    refine ⟨O∩S,hO.inter hSo,fun z hz=>⟨hKO hz,hTrack i hz⟩,inter_subset_right,?_,?_⟩
    · intro z hz
      exact (hGH (hS hz.2)).trans (hHL hz.1)
    · intro z hz
      exact (hNM (hS hz.2)).trans (hMLL z hz.1)

end GeneralMultibrot.ActualAKLSFiniteEquivariantQuotientSewCollars
