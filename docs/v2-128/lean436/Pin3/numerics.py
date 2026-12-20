"""Copy the numerical statements from the Lean model, leaving its experiment untouched."""


def expand(root, template):
    def section(module, start, end):
        text = (root / "lean436/Priv" / (module + ".lean")).read_text()
        i = text.index(start)
        return text[i:text.index(end, i)].strip() + "\n\n"

    fields = section("P8/Crossings", "theorem fieldSize", "theorem ceiling")
    fields += section("P8/Crossings", "theorem remainder", "def exactBound")
    strict = section("P11/Numerics", "def loss", "def total")
    strict += section("P11/Numerics", "theorem floorValue", "theorem monotone")
    strict = "namespace Strict\n" + strict.replace("29595", "29591") + "end Strict\n\n"
    bad = section("P14/Measure", "def badBound", "theorem badBound_mono_r")
    bound = section("P14/Measure", "def campaignBound", "/-- Main Pass 14")
    enclosure = section("P14/Owner", "theorem atom_mul_base5", "theorem campaignBound_mono")
    enclosure += section("P14/Owner", "theorem owner_campaignBound_enclosure",
                         "theorem owner_campaignBound_le_128")
    formula = (bad.replace("def badBound", "def badAt (free : ℕ)")
               + bound.replace("def campaignBound", "def privacyBoundOfFree (free : ℕ)")
               .replace("badBound n", "badAt free n"))
    formula = formula.replace("internal", "(reads free)").replace("Strict.loss", "lossAt free")
    return template.replace("-- PIN3_NUMERICS", fields + strict + bad + bound + enclosure).replace(
        "theorem count", formula + "theorem count")
