/- Exact Cmp path gluing in the actual marked finite orbit
complement. The common outer ray pieces are mapped literally;
inside the true corresponding cell only its sole terminal mark
is removed. This proves the proper class without requiring the
comparison to map the entire small filled Julia set. -/
module
public import GeneralMultibrot.ActualB13OnePunctureLandingClass
public import GeneralMultibrot.ActualB13SameDiskCapClass
@[expose] public section
noncomputable section
open Set Topology Metric Function
namespace GeneralMultibrot.ActualB13LandedPathClass
set_option maxHeartbeats 1700000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "𝔻"=>ball (0:ℂ) 1

theorem comp_join_eq (F:ℂ→ℂ)(g h:ℝ→ℂ):
    F∘join g h=join (F∘g) (F∘h):=by
  funext t
  by_cases e:t≤1/2
  · simp only[Function.comp_apply,join,if_pos e]
  · simp only[Function.comp_apply,join,if_neg e]

/-- Prefix and tail on the target are the literal chosen ones.
The two paths agree word-for-word on the physical common
exterior segment, and their different terminal tails have the
class of paths in the one genuine marked disk. -/
theorem actual_marked_cell_landed_prefix_Cmp {U U' Z':Set ℂ}
    (F:ℂ≃ₜℂ)(hCell:F '' U=U')
    {a b a' b' p:ℂ}(ha:F a=a')(hb:F b=b')
    {r r' g h:ℝ→ℂ}
    (G:LandedPath (U\{b}) a b g)(H:LandedPath (U'\{b'}) a' b' h)
    (hPrefix:FullPath Z'ᶜ p a' r')(hSame:EqOn (F∘r) r' I₁)
    {Φ Ψ:ℂ→ℂ}(hΦ:ContinuousOn Φ 𝔻)(hΨ:ContinuousOn Ψ U')
    (hΦm:MapsTo Φ 𝔻 U')(hΨm:MapsTo Ψ U' 𝔻)
    (hLeft:∀z∈𝔻,Ψ (Φ z)=z)(hRight:∀z∈U',Φ (Ψ z)=z)
    (h0:Φ 0=b')(hMarks:U'∩Z'⊆{b'})(hb':b'∈U'):
    Lnd Z'ᶜ (F∘join r g) (join r' h):=by
  have G':LandedPath (U'\{b'}) a' b' (F∘g):=by
    refine ⟨F.continuous.comp_continuousOn G.1,?_,?_,?_⟩
    · intro t ht
      have hg:=G.2.1 ht
      refine ⟨hCell ▸ mem_image_of_mem _ hg.1,?_⟩
      intro hbad
      exact hg.2 (mem_singleton_iff.2 (F.injective ((mem_singleton_iff.1 hbad).trans hb.symm)))
    · simp[G.2.2.1,ha]
    · simp[G.2.2.2,hb]
  have hTail:=actual_single_marked_disk_class hΦ hΨ hΦm hΨm hLeft hRight h0 hMarks G' H hb'
  have hP:Lnd Z'ᶜ (F∘r) r':=
    hPrefix.refl_class.congr (fun t ht=>(hSame ht).symm) (fun _ _=>rfl)
  have hJ:(F∘r) 1=(F∘g) 0:=
    (hSame oI).trans (hPrefix.2.2.2.trans G'.2.2.1.symm)
  rw[comp_join_eq]
  exact hP.cat hTail hJ

end GeneralMultibrot.ActualB13LandedPathClass
