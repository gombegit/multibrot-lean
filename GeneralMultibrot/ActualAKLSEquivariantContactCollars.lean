/- Preserve the entire literal analytic contour collars through
the global multiplier-equivariant extension, including outer and
inner seams. The outer collar splits into its physical inside and
outside parts; the latter is contracted into the actual closed
fundamental shell. No extra inserted transition map is needed. -/
module
public import GeneralMultibrot.ActualAKLSFiniteEquivariantQuotientSew

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualAKLSLiftedQuotientPhaseSew
open GeneralMultibrot.ActualAKLSDeckOverwrite
namespace GeneralMultibrot.ActualAKLSEquivariantContactCollars
set_option maxHeartbeats 4000000

theorem actual_equivariant_shell_retains_contour_collars
    {m:ℕ}(hm:0<m){a b:ℂ}(ha0:a≠0)(hb0:b≠0)
    (A B:ℕ→ℂ→ℂ)(βA:ℕ→NoWanderingDomains.BeltramiCoeff)
    (hA:∀j≤m,NoWanderingDomains.IsQCAnalytic (A j) (βA j))
    (hNA:∀i j,i<j→j≤m→A j '' closedBall (0:ℂ) 1⊆diskImage (A i))
    (hAScale:∀z,A m z=a*A 0 z)(hBScale:∀z,B m z=b*B 0 z)
    {G H:ℂ→ℂ}(hGeq:∀w,G (a*w)=b*G w)
    (hGH:EqOn G H (closure (diskImage (A 0))\innerDisk a (diskImage (A 0))))
    (hCollar:∀j≤m,∃V:Set ℂ,IsOpen V∧sphere (0:ℂ) 1⊆V∧∀z∈V,H (A j z)=B j z):
    ∀j≤m,∃V:Set ℂ,IsOpen V∧sphere (0:ℂ) 1⊆V∧∀z∈V,G (A j z)=B j z:=by
  let D:=diskImage (A 0)
  have hDo:IsOpen D:=(hA 0 (Nat.zero_le m)).1.1.isOpenMap _ isOpen_ball
  have hDcl:closure D=A 0 '' closedBall (0:ℂ) 1:=actual_diskImage_closure (hA 0 (Nat.zero_le m))
  have hAcl:A m '' closedBall (0:ℂ) 1=innerDisk a (closure D):=by
    rw [show A m=(fun z:ℂ=>a*z) ∘ A 0 from funext hAScale,hDcl]
    change ((fun z:ℂ=>a*z) ∘ A 0) '' closedBall (0:ℂ) 1=(fun z:ℂ=>a*z) '' (A 0 '' closedBall (0:ℂ) 1)
    rw [image_comp]
  have hInnerCl:closure (innerDisk a D)=A m '' closedBall (0:ℂ) 1:=
    (innerDisk_closure ha0 D).trans hAcl.symm
  have hDnest:closure (innerDisk a D)⊆D:=hInnerCl.symm ▸ hNA 0 m hm le_rfl
  have hNoOwn(j:ℕ)(hj:j≤m)(z:ℂ)(hz:z∈sphere (0:ℂ) 1):A j z∉diskImage (A j):=by
    rintro ⟨w,hw,he⟩
    have he':w=z:=(hA j hj).1.1.injective he
    exact (not_lt_of_ge (mem_sphere_zero_iff_norm.1 hz).ge) (mem_ball_zero_iff.1 (he' ▸ hw))
  let S:=D\closure (innerDisk a D)
  have hSo:IsOpen S:=hDo.sdiff isClosed_closure
  have hS:S⊆closure D\innerDisk a D:=fun z hz=>⟨subset_closure hz.1,fun h=>hz.2 (subset_closure h)⟩
  obtain ⟨U,hU,hUS,hUeq⟩:=hCollar 0 (Nat.zero_le m)
  obtain ⟨V,hV,hVS,hVeq⟩:=hCollar m le_rfl
  let W:=((U∩V)∩(A 0)⁻¹' (closure (innerDisk a D))ᶜ)∩(fun z:ℂ=>a*A 0 z)⁻¹' D
  have hW:IsOpen W:=((hU.inter hV).inter (isClosed_closure.isOpen_compl.preimage
    (hA 0 (Nat.zero_le m)).1.1.continuous)).inter
    (hDo.preimage (continuous_const.mul (hA 0 (Nat.zero_le m)).1.1.continuous))
  have hWS:sphere (0:ℂ) 1⊆W:=by
    intro z hz
    refine ⟨⟨⟨hUS hz,hVS hz⟩,?_⟩,?_⟩
    · intro he
      exact hNoOwn 0 (Nat.zero_le m) z hz (hDnest he)
    · change a*A 0 z∈D
      rw [←hAScale z]
      exact hNA 0 m hm le_rfl (mem_image_of_mem _ (sphere_subset_closedBall hz))
  have hOuter(z:ℂ)(hz:z∈W):G (A 0 z)=B 0 z:=by
    by_cases hIn:A 0 z∈closure D
    · exact (hGH ⟨hIn,fun h=>hz.1.2 (subset_closure h)⟩).trans (hUeq z hz.1.1.1)
    · have hShell:a*A 0 z∈closure D\innerDisk a D:=by
        refine ⟨subset_closure hz.2,?_⟩
        intro he
        have he':a⁻¹*(a*A 0 z)∈D:=(innerDisk_mem ha0).1 he
        rw [←mul_assoc,inv_mul_cancel₀ ha0,one_mul] at he'
        exact hIn (subset_closure he')
      apply mul_left_cancel₀ hb0
      calc
        b*G (A 0 z)=G (a*A 0 z):=(hGeq _).symm
        _=H (a*A 0 z):=hGH hShell
        _=H (A m z):=by rw [hAScale z]
        _=B m z:=hVeq z hz.1.1.2
        _=b*B 0 z:=hBScale z
  intro j hj
  by_cases hj0:j=0
  · subst j;exact ⟨W,hW,hWS,hOuter⟩
  by_cases hL:j=m
  · subst j
    refine ⟨W,hW,hWS,?_⟩
    intro z hz
    rw [hAScale z,hGeq,hOuter z hz,hBScale z]
  obtain ⟨O,hOo,hOS,hOeq⟩:=hCollar j hj
  let T:=O∩(A j)⁻¹' S
  have hTo:IsOpen T:=hOo.inter (hSo.preimage (hA j hj).1.1.continuous)
  refine ⟨T,hTo,?_,?_⟩
  · intro z hz
    refine ⟨hOS hz,?_⟩
    change A j z∈D\closure (innerDisk a D)
    refine ⟨hNA 0 j (Nat.pos_of_ne_zero hj0) hj (mem_image_of_mem _ (sphere_subset_closedBall hz)),?_⟩
    intro he
    rw [hInnerCl] at he
    exact hNoOwn j hj z hz (hNA j m (lt_of_le_of_ne hj hL) le_rfl he)
  · intro z hz
    exact (hGH (hS hz.2)).trans (hOeq z hz.1)

end GeneralMultibrot.ActualAKLSEquivariantContactCollars
