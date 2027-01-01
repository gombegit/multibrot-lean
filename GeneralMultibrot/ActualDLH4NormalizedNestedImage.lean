/- The exact integer-normalized nested inclusion obtained by
the actual common physical square retains the ENTIRE embedded
strip image and injectivity, independent of its chosen deck.
This allows all contact witnesses and spiral side crossings
to use that precise J rather than an independently shifted
nested inclusion. -/
module
public import GeneralMultibrot.ActualDLH4CommonPhysicalRingSquare
@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 800000

theorem actual_H4_normalized_nested_image {U K T:Set ℂ}
    (A:RingCoordinates U K)(D:RingCoordinates U T)
    {J:ℂ → ℂ}(Jm:MapsTo J (S D.h) (S A.h))
    (Je:∀z∈S D.h,A.P (J z)=D.P z)
    (Jp:∀z∈S D.h,J (z+1)=J z+1):
    InjOn J (S D.h) ∧ J ''S D.h=S A.h∩(A.P ⁻¹'T)ᶜ:=by
  have hJi:InjOn J (S D.h):=by
    intro z hz w hw he
    obtain ⟨n,hn⟩:=D.fibers z hz w hw (by rw [←Je _ hz,←Je _ hw,he])
    have hN:J w=J z+n:=by rw [hn,actual_H4_complex_deck_one Jp _ hz]
    have hC:(n:ℂ)=0:=by linear_combination -hN-he
    have hn0:n=0:=by exact_mod_cast hC
    simpa [hn0] using hn.symm
  refine ⟨hJi,subset_antisymm ?_ ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨Jm hz,by change A.P (J z)∉T;rw [Je _ hz];exact (D.chart.af.maps hz).2⟩
  · intro z hz
    obtain ⟨w,hw,he⟩:=D.chart.af.surj _ ⟨(A.chart.af.maps hz.1).1,hz.2⟩
    obtain ⟨n,hn⟩:=A.fibers _ (Jm hw) z hz.1 ((Je _ hw).trans he)
    exact ⟨w+n,add_mem hw n,(actual_H4_complex_deck_one Jp _ hw n).trans hn.symm⟩

end GeneralMultibrot.ActualDLRealAttachment
